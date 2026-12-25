"""
PORTAL STABILITY MAP
=====================
Systematic sweep over coupling parameters to classify portal regimes:
  1. Stable trapped portal (chirality opposed, energy sustained, at throat)
  2. Oscillatory throat-lock (chirality good, energy oscillates)
  3. Chirality leak (machines synchronize)
  4. Shell escape (machines drift from throat)

Parameters swept:
  - coupling_amp (α): amplitude coupling strength
  - throat_k: spring constant toward ln(φ)
  - mutual_k: mutual attraction strength
  - damping: shell velocity damping factor
"""

import numpy as np
import math
from itertools import product

PHI = (1+math.sqrt(5))/2; PHI_INV = PHI-1
D24 = 12; DA = 2*math.pi/D24; LN_PHI = math.log(PHI)
K = np.array([1.0, 1.08, 1.24])
eps = 0.05; g = 0.2; lp = 0.001
Lap = np.array([[-2,1,1],[1,-2,1],[1,1,-2]], dtype=float)
kth = np.array([0.2, 0.5, 0.9, 1.3, 1.8, 2.3])

class S:
    __slots__ = ['O','phi','z','zm','sh','sv','cs','ids']
    def __init__(self, O, phi=0):
        self.O = O.copy(); self.phi = phi
        self.z = 0.0; self.zm = 0.0; self.sh = 0.0; self.sv = 0.0
        self.cs = 0; self.ids = 0
    @property
    def k(self): return float(np.linalg.norm(self.O))
    @property
    def rho(self): k = self.k; return k/(1+k)
    @property
    def j(self): return float(np.imag(self.O[0]*np.conj(self.O[1])*self.O[2]))
    @property
    def jn(self): j = self.j; return j/(1+abs(j))
    @property
    def th(self): return DA * self.phi

def tick(s, amp_mod=0.0, shell_force=0.0, damping=0.8):
    O = s.O
    k_eff = K * (1.0 + amp_mod)
    nl = eps * O * (k_eff - np.abs(O)**2)
    cp = g * Lap.dot(O)
    ph = np.angle(O); mp = np.angle(np.sum(np.exp(1j*ph)))
    sf = lp * np.abs(O) * np.exp(1j*mp); cr = sf - lp*O
    s.O = O + nl + cp + cr
    s.phi = (s.phi + 1) % D24
    zi = PHI_INV * s.rho * math.cos(3*(s.th - 0.244))
    s.zm = 0.99*s.zm + 0.01*s.jn; s.z = zi + s.zm
    st = sum(1 for t in kth if s.k >= t); s.cs = st
    base = min(st, 8); sh = 1 if s.z > 0.3 else (-1 if s.z < -0.3 else 0)
    s.ids = max(0, min(8, base + sh))
    s.sv = s.sv * damping + eps * s.z + shell_force
    s.sh += s.sv


def run_portal(alpha, tk, mk, damp, N=3000):
    """Run one portal configuration and return classification metrics."""
    O_m = np.array([0.5+0.1j, 0.3-0.2j, 0.4+0.3j], dtype=complex)
    sA = S(O_m); sB = S(np.conj(O_m))
    
    # Burn in
    for _ in range(500):
        tick(sA, damping=damp); tick(sB, damping=damp)
    sA.sh = LN_PHI * 0.5; sB.sh = LN_PHI * 0.5
    sA.sv = 0; sB.sv = 0
    
    # Recording arrays
    Aj = np.zeros(N); Bj = np.zeros(N)
    Ah = np.zeros(N); Bh = np.zeros(N)
    ce = np.zeros(N); ct = np.zeros(N)
    
    for i in range(N):
        Aj[i] = sA.j; Bj[i] = sB.j
        Ah[i] = sA.sh; Bh[i] = sB.sh
        
        pA = math.exp(-(sA.sh - LN_PHI)**2 / 0.5)
        pB = math.exp(-(sB.sh - LN_PHI)**2 / 0.5)
        
        jo = abs(sA.j + sB.j); jt = abs(sA.j) + abs(sB.j) + 1e-12
        trap = 1 - jo/jt
        energy = (sA.k + sB.k) * trap * pA * pB
        ce[i] = energy; ct[i] = trap
        
        amp_A = alpha * pA * pB * (sB.rho - 0.5)
        amp_B = alpha * pA * pB * (sA.rho - 0.5)
        
        fA = -tk*(sA.sh - LN_PHI) - mk*(sA.sh - LN_PHI)*pB
        fB = -tk*(sB.sh - LN_PHI) - mk*(sB.sh - LN_PHI)*pA
        
        tick(sA, amp_mod=amp_A, shell_force=fA, damping=damp)
        tick(sB, amp_mod=amp_B, shell_force=fB, damping=damp)
    
    # Metrics from last 1000 steps
    L = 1000
    corr = np.corrcoef(Aj[-L:], Bj[-L:])[0,1] if np.std(Aj[-L:]) > 1e-12 else -1.0
    late_energy = ce[-L:].mean()
    late_trap = ct[-L:].mean()
    
    # Shell stability
    ah_mean = Ah[-L:].mean(); ah_std = Ah[-L:].std()
    bh_mean = Bh[-L:].mean(); bh_std = Bh[-L:].std()
    both_near = np.sum((np.abs(Ah[-L:]-LN_PHI)<0.3) & (np.abs(Bh[-L:]-LN_PHI)<0.3))
    
    # Energy stability (is it constant or oscillating?)
    e_std = ce[-L:].std()
    e_mean = ce[-L:].mean()
    e_cv = e_std / (e_mean + 1e-12)  # coefficient of variation
    
    # Shell escape check
    max_drift = max(abs(ah_mean - LN_PHI), abs(bh_mean - LN_PHI))
    
    # Chirality leak: are both J still correct sign?
    a_correct = np.sum(Aj[-L:] > 0) / L
    b_correct = np.sum(Bj[-L:] < 0) / L
    
    return {
        'corr': corr,
        'late_energy': late_energy,
        'late_trap': late_trap,
        'both_near': both_near,
        'both_near_pct': both_near / L,
        'ah_mean': ah_mean, 'ah_std': ah_std,
        'bh_mean': bh_mean, 'bh_std': bh_std,
        'e_cv': e_cv,
        'max_drift': max_drift,
        'a_chirality_pct': a_correct,
        'b_chirality_pct': b_correct,
    }


def classify(r):
    """Classify portal regime from metrics."""
    chirality_ok = r['corr'] < -0.95 and r['a_chirality_pct'] > 0.95 and r['b_chirality_pct'] > 0.95
    at_throat = r['both_near_pct'] > 0.5
    energy_sustained = r['late_energy'] > 0.1
    energy_stable = r['e_cv'] < 0.1
    
    if chirality_ok and at_throat and energy_sustained and energy_stable:
        return 'STABLE'
    elif chirality_ok and at_throat and energy_sustained and not energy_stable:
        return 'OSCILLATORY'
    elif chirality_ok and not at_throat:
        return 'ESCAPE'
    elif not chirality_ok and r['late_trap'] < 0.3:
        return 'CHIRALITY_LEAK'
    elif not chirality_ok:
        return 'WEAK_LEAK'
    else:
        return 'MIXED'


# ============================================================
# PARAMETER SWEEP
# ============================================================
print("=" * 80)
print("PORTAL STABILITY MAP — Parameter Sweep")
print("=" * 80)

# Sweep ranges
alphas = [0.0, 0.01, 0.03, 0.05, 0.10]
throat_ks = [0.0, 0.02, 0.05, 0.10, 0.15, 0.20, 0.30]
mutual_ks = [0.0, 0.02, 0.05, 0.10, 0.15]
dampings = [0.5, 0.7, 0.8, 0.9, 0.95]

# First: sweep throat_k vs damping with fixed alpha=0.03, mutual=0.10
print("\n--- Phase Diagram 1: throat_k vs damping (α=0.03, mutual=0.10) ---\n")

results_1 = {}
for tk in throat_ks:
    for d in dampings:
        r = run_portal(alpha=0.03, tk=tk, mk=0.10, damp=d, N=3000)
        c = classify(r)
        results_1[(tk, d)] = (c, r)

# Print as grid
header = f"{'tk\\damp':>10}" + "".join(f"{d:>10.2f}" for d in dampings)
print(header)
print("-" * len(header))
for tk in throat_ks:
    row = f"{tk:>10.2f}"
    for d in dampings:
        c, r = results_1[(tk, d)]
        symbol = {'STABLE':'★', 'OSCILLATORY':'~', 'ESCAPE':'↗', 
                  'CHIRALITY_LEAK':'✗', 'WEAK_LEAK':'◇', 'MIXED':'?'}[c]
        row += f"{symbol:>10}"
    print(row)

print(f"\n  ★=Stable  ~=Oscillatory  ↗=Escape  ✗=Chirality leak  ◇=Weak leak  ?=Mixed")

# Count regimes
counts = {}
for (c, r) in results_1.values():
    counts[c] = counts.get(c, 0) + 1
print(f"\n  Regime counts: {dict(sorted(counts.items()))}")


# Second: sweep alpha vs throat_k with fixed damping=0.8, mutual=0.10
print("\n\n--- Phase Diagram 2: alpha vs throat_k (damping=0.8, mutual=0.10) ---\n")

results_2 = {}
for a in alphas:
    for tk in throat_ks:
        r = run_portal(alpha=a, tk=tk, mk=0.10, damp=0.8, N=3000)
        c = classify(r)
        results_2[(a, tk)] = (c, r)

header = f"{'α\\tk':>10}" + "".join(f"{tk:>10.2f}" for tk in throat_ks)
print(header)
print("-" * len(header))
for a in alphas:
    row = f"{a:>10.2f}"
    for tk in throat_ks:
        c, r = results_2[(a, tk)]
        symbol = {'STABLE':'★', 'OSCILLATORY':'~', 'ESCAPE':'↗',
                  'CHIRALITY_LEAK':'✗', 'WEAK_LEAK':'◇', 'MIXED':'?'}[c]
        row += f"{symbol:>10}"
    print(row)

counts2 = {}
for (c, r) in results_2.values():
    counts2[c] = counts2.get(c, 0) + 1
print(f"\n  Regime counts: {dict(sorted(counts2.items()))}")


# Third: sweep mutual_k vs throat_k with fixed alpha=0.03, damping=0.8
print("\n\n--- Phase Diagram 3: mutual_k vs throat_k (α=0.03, damping=0.8) ---\n")

results_3 = {}
for mk in mutual_ks:
    for tk in throat_ks:
        r = run_portal(alpha=0.03, tk=tk, mk=mk, damp=0.8, N=3000)
        c = classify(r)
        results_3[(mk, tk)] = (c, r)

header = f"{'mk\\tk':>10}" + "".join(f"{tk:>10.2f}" for tk in throat_ks)
print(header)
print("-" * len(header))
for mk in mutual_ks:
    row = f"{mk:>10.2f}"
    for tk in throat_ks:
        c, r = results_3[(mk, tk)]
        symbol = {'STABLE':'★', 'OSCILLATORY':'~', 'ESCAPE':'↗',
                  'CHIRALITY_LEAK':'✗', 'WEAK_LEAK':'◇', 'MIXED':'?'}[c]
        row += f"{symbol:>10}"
    print(row)

counts3 = {}
for (c, r) in results_3.values():
    counts3[c] = counts3.get(c, 0) + 1
print(f"\n  Regime counts: {dict(sorted(counts3.items()))}")


# ============================================================
# DETAILED ANALYSIS OF BOUNDARIES
# ============================================================
print(f"\n\n{'='*80}")
print("BOUNDARY ANALYSIS — Where do regime transitions happen?")
print("="*80)

# Find minimum throat_k that gives STABLE for each damping
print("\n--- Minimum throat_k for stability (α=0.03, mutual=0.10) ---")
for d in dampings:
    for tk in throat_ks:
        c, r = results_1[(tk, d)]
        if c == 'STABLE':
            print(f"  damping={d:.2f}: min throat_k = {tk:.2f} "
                  f"(energy={r['late_energy']:.4f}, drift={r['max_drift']:.4f})")
            break
    else:
        print(f"  damping={d:.2f}: NO STABLE REGIME FOUND")

# Check: does alpha=0 work? (uncoupled machines)
print("\n--- Does the portal work WITHOUT amplitude coupling? (α=0) ---")
for tk in throat_ks:
    c, r = results_2[(0.0, tk)]
    if c == 'STABLE':
        print(f"  throat_k={tk:.2f}: {c} (E={r['late_energy']:.4f})")

# Find the stability basin boundaries
print("\n--- Stability basin summary ---")
total_configs = len(results_1) + len(results_2) + len(results_3)
all_stable = sum(1 for v in list(results_1.values()) + list(results_2.values()) + list(results_3.values()) 
                 if v[0] == 'STABLE')
all_escape = sum(1 for v in list(results_1.values()) + list(results_2.values()) + list(results_3.values()) 
                 if v[0] == 'ESCAPE')
all_leak = sum(1 for v in list(results_1.values()) + list(results_2.values()) + list(results_3.values()) 
               if v[0] in ('CHIRALITY_LEAK', 'WEAK_LEAK'))

print(f"  Total configurations tested: {total_configs}")
print(f"  Stable portal: {all_stable} ({100*all_stable/total_configs:.1f}%)")
print(f"  Shell escape:  {all_escape} ({100*all_escape/total_configs:.1f}%)")
print(f"  Chirality leak: {all_leak} ({100*all_leak/total_configs:.1f}%)")
print(f"  Other: {total_configs - all_stable - all_escape - all_leak}")

if all_stable / total_configs > 0.5:
    print(f"\n  → BROAD BASIN: Portal is stable over majority of parameter space")
elif all_stable / total_configs > 0.2:
    print(f"\n  → MODERATE BASIN: Portal requires tuning but not a narrow sweet spot")
else:
    print(f"\n  → NARROW BASIN: Portal is fragile, requires careful parameter selection")

print(f"\n{'='*80}")
print("The portal stability map is complete.")
print("="*80)

