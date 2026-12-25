module

public import TriOctagon.Switch

/-! GM01–03, observation section. An inverse calculation for two neutral-start
trials with independent rows, zero baseline mass and known geometric coefficients.
The work datum is an external premise, not inferred from the same fitted model. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Calibration
open Switch

structure Scale where
  a : ℝ
  k : ℝ
  S : ℝ
  positive : 0 < a
  storage : 0 < S

structure Trial where
  j : ℝ
  l : ℝ
  load : ℝ
  gain : ℝ
  active : load ≠ 0

-- G and C are absorbed into j and l.
def Fits (p : Scale) (u : Trial) :=
  u.load*(p.a^2*u.j + p.k^2*u.l) + 4*p.S*u.gain*(u.gain-1) = 0

def SameOrbit (p q : Scale) :=
  ∃ c : ℝ, 0 < c ∧ q.a = c*p.a ∧ q.S = c^2*p.S ∧ (q.k = c*p.k ∨ q.k = -(c*p.k))

def Independent (u v : Trial) := u.j*v.l-u.l*v.j ≠ 0

variable {p q : Scale} {u v : Trial}

theorem row (hu : Fits p u) :
    p.a^2/p.S*u.j + p.k^2/p.S*u.l = -(4*u.gain*(u.gain-1))/u.load := by
  simpa only [one_mul] using
    (ratio_row (G:=1) (C:=1) (α:=p.a) (κ:=p.k) (j:=u.j) (k:=u.l) (s:=u.gain)
      p.storage u.active (by simpa only [Fits,one_mul] using hu))

theorem ratios (h : Independent u v) (pu : Fits p u) (pv : Fits p v)
    (qu : Fits q u) (qv : Fits q v) :
    p.a^2/p.S = q.a^2/q.S ∧ p.k^2/p.S = q.k^2/q.S := by
  have a := recover_ratios h (row pu) (row pv)
  have b := recover_ratios h (row qu) (row qv)
  exact ⟨a.1.trans b.1.symm, a.2.trans b.2.symm⟩

theorem orbit (h : p.a^2/p.S = q.a^2/q.S ∧ p.k^2/p.S = q.k^2/q.S) :
    SameOrbit p q := by
  let c := q.a/p.a
  have hc := div_pos q.positive p.positive
  have ha : q.a = c*p.a := (div_mul_cancel₀ _ p.positive.ne').symm
  have hs : q.S = c^2*p.S := by
    apply mul_left_cancel₀ (pow_ne_zero 2 p.positive.ne')
    rw [(div_eq_div_iff p.storage.ne' q.storage.ne').mp h.1,ha]
    ring
  refine ⟨c,hc,ha,hs,?_⟩
  have hk := (div_eq_div_iff p.storage.ne' q.storage.ne').mp h.2
  rw [hs] at hk
  have he : q.k^2 = (c*p.k)^2 := by
    apply mul_right_cancel₀ p.storage.ne'
    rw [← hk]
    ring
  exact sq_eq_sq_iff_eq_or_eq_neg.mp he

theorem preserves (h : SameOrbit p q) (hu : Fits p u) : Fits q u := by
  obtain ⟨c,_,ha,hs,hk⟩ := h
  unfold Fits at *
  rw [ha,hs]
  rcases hk with hk | hk <;> rw [hk] <;> linear_combination c^2 * hu

theorem complete (h : Independent u v) (pu : Fits p u) (pv : Fits p v) :
    (Fits q u ∧ Fits q v) ↔ SameOrbit p q :=
  ⟨fun w => orbit (ratios h pu pv w.1 w.2),
   fun e => ⟨preserves e pu,preserves e pv⟩⟩

-- Independent weighted loaded work, not unloaded endpoint energy.
def Work (p : Scale) (s w : ℝ) := w + 4*p.S*s*(s-1) = 0

theorem identifies {s w : ℝ} (h : Independent u v) (pu : Fits p u) (pv : Fits p v)
    (pw : Work p s w) (hs : s ≠ 0) (ho : s ≠ 1) :
    (Fits q u ∧ Fits q v ∧ Work q s w) ↔
      q.a = p.a ∧ q.S = p.S ∧ (q.k = p.k ∨ q.k = -p.k) := by
  constructor
  · rintro ⟨qu,qv,qw⟩
    obtain ⟨c,hc,ha,he,hk⟩ := (complete h pu pv).mp ⟨qu,qv⟩
    have hh : q.S = p.S := by
      apply mul_right_cancel₀ (show 4*s*(s-1) ≠ 0 from
        mul_ne_zero (mul_ne_zero (by norm_num) hs) (sub_ne_zero.mpr ho))
      unfold Work at pw qw
      linear_combination qw - pw
    have hc2 : c^2 = 1 := by
      apply mul_right_cancel₀ p.storage.ne'
      rw [one_mul,← he,hh]
    have hc1 : c = 1 := by nlinarith
    rw [hc1,one_mul] at ha hk
    exact ⟨ha,hh,hk⟩
  · rintro ⟨ha,hh,hk⟩
    have hor : SameOrbit p q := by
      refine ⟨1,by norm_num,?_,?_,?_⟩ <;> simp [ha,hh,hk]
    exact ⟨preserves hor pu,preserves hor pv,by simpa [Work,hh] using pw⟩

theorem blind (p : Scale) {s : ℝ} (h : s = 0 ∨ s = 1) (w : ℝ) :
    Work p s w ↔ w = 0 := by
  rcases h with rfl | rfl <;> simp [Work]

theorem instability {d δ M : ℝ} (hd : 0 < d) (hδ : 0 < δ) (hm : 0 < M) :
    ∃ s : ℝ, 1 < s ∧ s < 1+δ ∧ ∀ w : ℝ, M < estimate (w-d) s - estimate w s := by
  let t := min (δ/2) (min 1 (d/(16*M)))
  have hp : 0 < t := by unfold t; positivity
  have ht : t ≤ δ/2 := min_le_left _ _
  have hu : t ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hb : t ≤ d/(16*M) := (min_le_right _ _).trans (min_le_right _ _)
  have he := (le_div_iff₀ (by positivity : 0 < 16*M)).mp hb
  refine ⟨1+t,by linarith,by linarith,?_⟩
  intro w
  rw [estimate,estimate,← sub_div,add_sub_cancel_left,lt_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hu) (mul_nonneg hm.le hp.le)]

end TriOctagon.Calibration
