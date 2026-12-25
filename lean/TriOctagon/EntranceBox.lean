module

public import TriOctagon.StripLift

/-! A second trapping test for the last step in Paper G. The transformed
one-step map is H ∘ Fhat. Its weights are chosen independently of M3. -/
@[expose] public section
noncomputable section
namespace TriOctagon.EntranceBox
open Strip StripGraph StripNewton StripCase StripEndpoint Alternating Metric

/-- Original m3_accepted_support.json, exact_receipts.qbox, common denominator 2^273. -/
def saved : Fin 5 → Cell := ![
  (-923507597258425570997297512794547312654235199168839536688733614516921155915421327,
   -923507597258425570997297512794547312654235199168839536662709624455612638578111409),
  (-966479792713160776710568419946820366068653497104655052226047646308351715718956824,
   -966479792713160776710568419946820366068653497104655052199256400769614610044222632),
  (-1177973848580062307420606186422540768976714144160487819599296324571831781222140270,
   -1177973848580062307420606186422540768976714144160487819569264048667210461015088082),
  (154043121777247465796720074543412264992565657389223406384934988973644109279162531,
   154043121777247465796720074543412264992565657389223406402847158442869130587857589),
  (-6636254161264649046388226971954058520316105001807326645373010702397894966166799336,
   -6636254161264649046388226971954058520316105001807326645303720712794908220205282552)]
def binary : ℝ := 15177100720513508366558296147058741458143803430094840009779784451085189728165691392
def X300 (v : V) := ∀ i, In (saved i) (v i * binary)

def weights : Fin 5 → ℤ := ![39,40,45,22,100]
def wt (i : Fin 5) : ℝ := weights i
def radius : ℝ := 13 / 10^8
def rate : ℝ := 39/40
def Near (z x : V) (r : ℝ) := ∀ i, |x i - z i| ≤ wt i * r
def Tight (z : V) := dist z target ≤ 8/(3*10^6)

theorem bounds (i : Fin 5) : 0 < wt i ∧ wt i ≤ 100 := by
  fin_cases i <;> norm_num [wt,weights]

theorem rate_bound : 0 < rate ∧ rate < 1 := by norm_num [rate]
theorem rad_pos : 0 < radius := by norm_num [radius]

variable {u : BranchChart.U} {m : ℝ} {x z : V} {r : ℝ}

theorem Tight.root (h : Seed u m) (hz : z ∈ domain)
    (he : BranchChart.q (paper u m (1/200)) z = reflect z) : Tight z := by
  have hp := h.params (μ:=1/200) (by norm_num [window])
  have hl := hp.lip hz member
  rw [(hp.fixed_iff _).mpr he] at hl
  unfold Tight
  linarith only [hl,StripEndpoint.error h,dist_triangle z (update (paper u m (1/200)) target) target]

theorem Tight.coord (h : Tight z) (i : Fin 5) :
    |z i - target i| ≤ 8/(3*10^6) := by
  rw [Tight,dist_eq_norm] at h
  simpa [Real.norm_eq_abs] using (norm_le_pi_norm (z-target) i).trans h

theorem start (h : Tight z) (hx : X300 x) : Near z (reflect x) radius := by
  intro i
  obtain ⟨hl,hu⟩ := abs_le.mp (h.coord i)
  obtain ⟨h₁,h₂⟩ := hx i
  rw [abs_le,BranchChart.reflect_coord]
  fin_cases i <;> norm_num [saved,binary,target,endInt,wt,weights,radius] at hl hu h₁ h₂ ⊢ <;>
    constructor <;> linarith only [hl,hu,h₁,h₂]

theorem Near.mono {s : ℝ} (h : Near z x r) (hs : r ≤ s) : Near z x s :=
  fun i => (h i).trans (mul_le_mul_of_nonneg_left hs (bounds i).1.le)

theorem Near.dist_bound (h : Near z x r) (hr : 0 ≤ r) : dist x z ≤ 100*r := by
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Pi.sub_apply,Real.norm_eq_abs]
  exact (h i).trans (mul_le_mul_of_nonneg_right (bounds i).2 hr)

theorem Near.mem (h : Near z x radius) (hz : Tight z) : x ∈ domain := by
  have hc : dist target c ≤ 19/10^6 := by
    rw [dist_eq_norm]
    apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
    intro i
    fin_cases i <;> norm_num [target,endInt,c,center,Real.norm_eq_abs]
  have hd := h.dist_bound rad_pos.le
  change dist x c ≤ r₀
  unfold radius at hd
  unfold Tight at hz
  unfold r₀
  linarith only [dist_triangle x z c,dist_triangle z target c,hd,hz,hc]

theorem Near.up (h : Near z x radius) (hz : Tight z) : Up x := by
  intro i
  obtain ⟨hl,hu⟩ := abs_le.mp (hz.coord i)
  obtain ⟨h₁,h₂⟩ := abs_le.mp (h i)
  fin_cases i <;> norm_num [U,scaleM3,target,endInt,wt,weights,radius] at hl hu h₁ h₂ ⊢ <;>
    constructor <;> linarith only [hl,hu,h₁,h₂]

end TriOctagon.EntranceBox
