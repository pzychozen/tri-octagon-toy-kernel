"""One change to A. Read B, then replace both incoming quantities by the control tape."""
import math
from copy import deepcopy
import numpy as np
from originals import portal_geometry as pg
from baseline import save

WRITE, FREE = 64, 1024
LAGS = [0,4,16,32,64,128,256,512,1024]
ROTATION = .05
FLOOR = 1.e-12
OFFSETS = np.linspace(-.06,.06,8)


def phase(s):
    return float(np.angle(s.Omega.sum()))


def read(s):
    return np.array([s.kappa, s.shell_h, math.log(abs(s.Omega[2])/abs(s.Omega[0])),
                     phase(s), s.jeff, s.z_mem])


def make_pair(donor=0., receiver=0., settle=3000):
    pair = pg.PortalSystem()
    if donor or receiver:
        # Prepare independent common phases before burn-in. Use exactly the original radial seed.
        a = pg.GeoState()
        b = a.create_antimatter()
        a.Omega *= np.exp(1j*donor)
        b.Omega *= np.exp(-1j*receiver)
        for s,e in [(a,pair.engine_A),(b,pair.engine_B)]:
            for _ in range(500):
                e.step(s)
            s.shell_h = .5 * pg.LN_PHI
            s.shell_vel = 0.
        pair.state_A, pair.state_B = a,b
    for _ in range(settle):
        pair.step()
    return pair


def receive(pair, b, rho, p, spring_p=None):
    # Inputs at n affect B at n+1. No direct phase is given to B.
    pb = pair.portal_proximity(b)
    amp = pair.coupling_amp*p*pb*(rho-.5)
    force = (-pair.throat_k*(b.shell_h-pg.LN_PHI)
             -pair.mutual_k*(b.shell_h-pg.LN_PHI)*(p if spring_p is None else spring_p))
    pair.engine_B.step(b, amp_mod=amp, shell_force=force)


def record(base, bit, size=0., duration=WRITE):
    sim = deepcopy(base)
    sim.state_A.Omega *= (1.+size)*np.exp(1j*ROTATION*bit)
    tape, readings = [], []
    witness = deepcopy(base.state_B)
    for t in range(duration):
        a,b = sim.state_A,sim.state_B
        assert a.jeff>0 and b.jeff<0
        tape.append((a.rho, sim.portal_proximity(a)))
        if t < WRITE:
            receive(base, witness, *tape[-1])
        sim.step()
        if t < WRITE:
            assert np.array_equal(witness.Omega,b.Omega) and witness.shell_h==b.shell_h
        readings.append(read(b))
    return np.array(tape), np.array(readings)


def replay(pair, tape, control, route="both", duration=WRITE+FREE):
    b = deepcopy(pair.state_B)
    readings = []
    for t in range(duration):
        rho,p = control[t]
        sp = p
        if t < WRITE:
            other_rho, other_p = tape[t]
            if route in ("both","rho"):
                rho = other_rho
            if route in ("both","gate","gain"):
                p = other_p
            if route in ("both","gate","spring"):
                sp = other_p
        receive(pair,b,rho,p,sp)
        assert b.jeff < 0
        readings.append(read(b))
    return np.array(readings)


def default():
    base = make_pair()
    control, ref = record(base,0,duration=WRITE+FREE)
    assert np.array_equal(replay(base,control,control),ref)
    result, detail = [], []
    names = ["k","h","log_r2_r0","angle","J","zmem"]
    for name,bit,size in [("phase+",1,0.),("phase-",-1,0.),("radial+",0,.05)]:
        tape, actual = record(base, bit, size)
        for route in ["both","blocked","gate","rho","gain","spring"]:
            obs = replay(base,tape,control,route)
            diff = obs - ref
            if route == "both":
                assert np.array_equal(obs[:WRITE],actual)
                for t,change in enumerate(diff):
                    detail.append(dict(test=name,tick=t+1,after_cut=max(t+1-WRITE,0),
                                       rho_in_change=tape[t,0]-control[t,0] if t<WRITE else 0.,
                                       p_in_change=tape[t,1]-control[t,1] if t<WRITE else 0.,
                                       **dict(zip(names,change))))
            if route=="blocked":
                assert not np.any(diff)
            for j,measure in enumerate(names):
                y = diff[:,j]
                nz = np.flatnonzero(abs(y)>FLOOR)
                delayed = np.flatnonzero(abs(y[WRITE:])>FLOOR)
                result.append(dict(test=name,route=route,measure=measure,
                         first_tick=int(nz[0])+1 if len(nz) else None,
                         signed_at_write=y[WRITE-1], peak_abs=np.max(abs(y)),
                         last_after_cut=int(delayed[-1])+1 if len(delayed) else None,
                         **{f"lag_{lag}":y[WRITE-1+lag] for lag in LAGS[1:]}))
    save("receiver_trace", detail)
    save("route_checks", result)
    for r in result:
        if r["test"]=="phase+" and r["measure"] in ("k","h","angle","log_r2_r0"):
            print(*(r[k] for k in ["route","measure","first_tick","signed_at_write","last_after_cut"]))


def transfer():
    # No calibration on test pairs. The donor direction is balanced within every pair.
    # B only has its own pre-pulse measurement, sampled at the same period-four clock phase.
    base_angle = phase(pg.PortalSystem().state_B)
    refs = base_angle - OFFSETS
    cases, details = [], []
    for j,y in enumerate(OFFSETS):
        group = []
        for i,x in enumerate(OFFSETS):
            q = make_pair(x,y)
            control, expected = record(q,0,duration=WRITE+FREE)
            signals = {bit: record(q,bit) for bit in (-1,1)}
            group.append((q,control,expected,signals))
        for i,(q,control,expected,signals) in enumerate(group):
            pre = read(q.state_B)
            # Use a different donor, same receiver and time. Cross both foreign signs
            # with both assigned signs, so the tape is independent of the assigned sign.
            foreign = group[(i+1)%len(group)][3]
            block = replay(q,control,control,"blocked")
            assert np.array_equal(block,expected)
            for bit in (-1,1):
                actual = replay(q,signals[bit][0],control)
                assert np.array_equal(actual[:WRITE],signals[bit][1])
                tests = [("open",bit,actual), ("blocked",0,block)]
                for fb in (-1,1):
                    tests.append(("foreign",fb,replay(q,foreign[fb][0],control)))
                for trial,played,trace in tests:
                    for lag in LAGS:
                        now = trace[WRITE-1+lag]
                        delta = now-pre
                        origin = int(np.argmin(abs(refs-now[3])))
                        details.append(dict(trial=trial, donor=i, receiver=j, assigned=bit,
                                played=played,lag=lag, ID_decoded=origin, phase_change=delta[3],
                                dk=delta[0],dh=delta[1],dlog_ratio=delta[2],dzmem=delta[5]))
    save("pair_trials",details)
    for trial in ["open","blocked","foreign"]:
        for lag in LAGS:
            rows = [r for r in details if r["trial"]==trial and r["lag"]==lag]
            origin = np.array([r["ID_decoded"]==r["receiver"] for r in rows])
            assigned = np.array([r["assigned"] for r in rows])
            for measure in ["dk","dh","dlog_ratio","phase_change","dzmem"]:
                # Positive rotation => lower gain for this sign and shell placement.
                # J_B is negative so a reduced magnitude increases its smoothed value.
                y = np.array([r[measure] for r in rows])
                sign = 1 if measure=="dzmem" else -1
                for floor in [FLOOR,1e-9,1e-7]:
                    pred = np.sign(y)*sign
                    pred[abs(y)<=floor] = 0
                    right = pred==assigned
                    tied = pred==0
                    cases.append(dict(trial=trial,lag=lag,measure=measure,floor=floor,n=len(rows),
                          correct=int(right.sum()), unresolved=int(tied.sum()),
                          score=(right.sum()+.5*tied.sum())/len(rows), origin=int(origin.sum()),
                          joint=int((origin & right).sum()), median_abs=np.median(abs(y)),
                          min_abs=np.min(abs(y)), max_abs=np.max(abs(y))))
    save("pair_scores", cases)
    for row in cases:
        if row["floor"]==FLOOR and row["measure"] in ("dk","dh","dlog_ratio","dzmem") and (
                row["trial"]=="open" or row["lag"]==0):
            print(*(row[k] for k in ("trial","lag","measure","correct","unresolved","score","origin","median_abs")))


if __name__ == "__main__":
    default()
    transfer()
