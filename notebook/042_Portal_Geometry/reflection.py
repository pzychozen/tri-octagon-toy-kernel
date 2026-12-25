"""Which changes to A are invisible? Which part of B sustains the late response?"""
from copy import deepcopy
import numpy as np
from originals import portal_geometry as pg
from baseline import save
from probe import make_pair, phase, read, receive, WRITE, ROTATION


def mirror_test():
    table = []
    for setting in ["settled", "fresh"]:
        p = make_pair() if setting=="settled" else pg.PortalSystem()
        if setting=="fresh":
            p.state_A = pg.GeoState(shell_h=.5*pg.LN_PHI)
            p.state_B = p.state_A.create_antimatter()
            p.state_B.shell_h = p.state_A.shell_h
        for change,op in [("mirror",lambda z:-z.conj()), ("conjugate",lambda z:z.conj()),
                          ("half_turn",lambda z:-z), ("small_turn",lambda z:z*np.exp(.05j))]:
            a = deepcopy(p)
            b = deepcopy(p)
            b.state_A.Omega = op(a.state_A.Omega)
            d = np.angle(np.exp(1j*(phase(b.state_A)-phase(a.state_A))))
            dj = b.state_A.jeff - a.state_A.jeff
            v = []
            for i in range(512):
                a.step()
                b.step()
                v.append([abs(b.state_A.jeff-a.state_A.jeff),
                          abs(b.portal_proximity(b.state_A)-a.portal_proximity(a.state_A)),
                          abs(b.state_A.rho-a.state_A.rho),
                          np.linalg.norm(a.state_B.Omega-b.state_B.Omega),
                          abs(a.state_B.shell_h-b.state_B.shell_h),
                          abs(phase(a.state_B)-phase(b.state_B))])
            v = np.array(v)
            nz = np.flatnonzero(v[:,3]>1.e-12)
            if change=="mirror":
                assert v.max()<1.e-12
            table.append(dict(setting=setting,change=change,initial_angle_delta=d,
                         initial_J_delta=dj,first_B_tick=int(nz[0])+1 if len(nz) else None,
                         **dict(zip(["max_A_dJ","max_A_dp","max_A_drho","max_B_dOmega","max_B_dh","max_B_dphase"],
                                    v.max(axis=0)))))
    save("reflection", table)
    for r in table:
        print(r["setting"],r["change"],r["initial_angle_delta"],r["max_B_dOmega"],r["max_B_dh"])


def after():
    q = make_pair()
    alt = deepcopy(q)
    alt.state_A.Omega *= np.exp(1j*ROTATION)
    for _ in range(WRITE):
        q.step()
        alt.step()
    variants = {"intact":deepcopy(alt.state_B), "reset_once":deepcopy(alt.state_B),
                "hold_to_control":deepcopy(alt.state_B),"only_memory":deepcopy(q.state_B)}
    variants["reset_once"].z_mem = q.state_B.z_mem
    variants["only_memory"].z_mem = alt.state_B.z_mem
    rows = []
    for t in range(1600):
        rho, gate = q.state_A.rho, q.portal_proximity(q.state_A)
        variants["hold_to_control"].z_mem = q.state_B.z_mem
        q.step()
        for name,b in variants.items():
            receive(q,b,rho,gate)
            diff = read(b) - read(q.state_B)
            rows.append(dict(case=name,lag=t+1,dk=diff[0],dh=diff[1],dmem=diff[5],dangle=diff[3]))
    save("memory_ablation", rows)
    for name in variants:
        data = [r for r in rows if r["case"]==name]
        print(name, "last |h|>1e-12",max([r["lag"] for r in data if abs(r["dh"])>1.e-12] or [0]),
              "last |mem|>1e-12",max([r["lag"] for r in data if abs(r["dmem"])>1.e-12] or [0]),
              "h and memory at 256",data[255]["dh"],data[255]["dmem"])


if __name__ == "__main__":
    mirror_test()
    after()
