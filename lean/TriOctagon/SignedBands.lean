module

public import TriOctagon.SpeedProfile

/-! SIM05 collective cancellation and finite-population variance tests. -/

@[expose] public section
noncomputable section
namespace TriOctagon.Speed

structure Band where
  lo : ℝ
  hi : ℝ

end TriOctagon.Speed

namespace TriOctagon.Speed.Band

def has (I : Band) (x : ℝ) := I.lo ≤ x ∧ x ≤ I.hi
def inside (I J : Band) := J.lo ≤ I.lo ∧ I.hi ≤ J.hi
def cap (I J : Band) : Band := ⟨max I.lo J.lo,min I.hi J.hi⟩
def mid (I : Band) := (I.lo+I.hi)/2
def rad (I : Band) := (I.hi-I.lo)/2
def lower (I : Band) := max 0 (max I.lo (-I.hi))
def upper (I : Band) := |I.mid| + I.rad
def symmetric (P : ℝ) : Band := ⟨-P,P⟩
def average (I : Fin 8 → Band) : Band := ⟨mean (fun i => (I i).lo),mean (fun i => (I i).hi)⟩
def unsigned (I : Fin 8 → Band) := mean (fun i => (I i).upper)

theorem cap_has {I J : Band} {x : ℝ} (h : I.has x) (g : J.has x) :
    (I.cap J).has x := ⟨max_le h.1 g.1,le_min h.2 g.2⟩

theorem upper_eq (I : Band) : I.upper = max (-I.lo) I.hi := by
  rw [upper,mid,rad,abs_eq_max_neg,← max_add_add_right]
  rw [max_comm]
  congr 1 <;> ring

theorem bound {I : Band} {x : ℝ} (hx : I.has x) : I.lower ≤ |x| ∧ |x| ≤ I.upper := by
  rw [lower,upper_eq,abs_eq_max_neg]
  exact ⟨max_le (by rw [← abs_eq_max_neg]; exact abs_nonneg _)
    (max_le_max hx.1 (neg_le_neg hx.2)),max_le (hx.2.trans (le_max_right _ _))
    ((neg_le_neg hx.1).trans (le_max_left _ _))⟩

theorem nested {I J : Band} (h : I.inside J) : J.lower ≤ I.lower ∧ I.upper ≤ J.upper := by
  rw [upper_eq,upper_eq]
  exact ⟨max_le_max le_rfl (max_le_max h.1 (neg_le_neg h.2)),max_le_max (neg_le_neg h.1) h.2⟩

theorem average_has {I : Fin 8 → Band} {x : Fin 8 → ℝ} (h : ∀ i, (I i).has (x i)) :
    (average I).has (mean x) :=
  ⟨mean_mono fun i => (h i).1,mean_mono fun i => (h i).2⟩

theorem midpoint (I : Fin 8 → Band) :
    (average I).mid = mean (fun i => (I i).mid) ∧
    (average I).rad = mean (fun i => (I i).rad) := by
  simp only [mid,rad,average,mean,← Finset.sum_div,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  constructor <;> ring

theorem cancellation (I : Fin 8 → Band) :
    unsigned I - (average I).upper =
      mean (fun i => |(I i).mid|) - |mean (fun i => (I i).mid)| := by
  rw [upper,(midpoint I).1,(midpoint I).2,unsigned]
  simp only [upper,mean,Finset.sum_add_distrib]
  ring

theorem collective {I : Fin 8 → Band} {x P : Fin 8 → ℝ}
    (h : ∀ i, (I i).has (x i)) (hp : ∀ i, (I i).inside (symmetric (P i))) :
    (average I).lower ≤ |mean x| ∧ |mean x| ≤ (average I).upper ∧
    (average I).upper ≤ unsigned I ∧ unsigned I ≤ mean P := by
  obtain ⟨hl,hu⟩ := bound (average_has h)
  refine ⟨hl,hu,?_,mean_mono ?_⟩
  · linarith only [cancellation I, abs_mean (fun i => (I i).mid)]
  · intro i
    simpa [upper_eq,symmetric] using (nested (hp i)).2

theorem refinement {I J : Fin 8 → Band} (h : ∀ i, (I i).inside (J i)) :
    (average J).lower ≤ (average I).lower ∧ (average I).upper ≤ (average J).upper ∧
      unsigned I ≤ unsigned J := by
  have he : (average I).inside (average J) :=
    ⟨mean_mono fun i => (h i).1,mean_mono fun i => (h i).2⟩
  exact ⟨(nested he).1,(nested he).2,mean_mono fun i => (nested (h i)).2⟩

end TriOctagon.Speed.Band

namespace TriOctagon.Speed

/-- Both orientations occur, with diagonal zero in the exact pair sum. -/
def spread {m : ℕ} (p : Fin m → Fin m → ℝ) :=
  (∑ i, ∑ j, p i j ^ 2) / (2*(m:ℝ)^2)

theorem pair_identity {m : ℕ} (x : Fin m → ℝ) :
    spread (fun i j => x i-x j) = variance x := by
  have h (i j : Fin m) : (x i-x j)^2 = (x i)^2+(x j)^2-2*x i*x j := by ring
  simp only [spread,h,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    ← Finset.sum_mul,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,variance,mean]
  by_cases hm : (m:ℝ) = 0
  · simp [hm]
  · field_simp
    ring

theorem spread_mono {m : ℕ} {p q : Fin m → Fin m → ℝ}
    (h : ∀ i j, |p i j| ≤ |q i j|) : spread p ≤ spread q := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h i j) 2

theorem variance_tests {m : ℕ} (x : Fin m → ℝ) (I : Fin m → Fin m → Band)
    (h : ∀ i j, (I i j).has (x i - x j)) (ref : ℝ) :
    let L := spread (fun i j => (I i j).lower)
    let U := spread (fun i j => (I i j).upper)
    L ≤ variance x ∧ variance x ≤ U ∧
      (0 < ref-U → variance x < ref) ∧ (0 < L-ref → ref < variance x) := by
  have hl : spread (fun i j => (I i j).lower) ≤ variance x := by
    rw [← pair_identity]
    apply spread_mono
    intro i j
    rw [abs_of_nonneg (show 0 ≤ (I i j).lower by exact le_max_left _ _)]
    exact (Band.bound (h i j)).1
  have hu : variance x ≤ spread (fun i j => (I i j).upper) := by
    rw [← pair_identity]
    exact spread_mono fun i j => (Band.bound (h i j)).2.trans (le_abs_self _)
  exact ⟨hl,hu,fun h' => hu.trans_lt (sub_pos.mp h'),fun h' => (sub_pos.mp h').trans_le hl⟩

end TriOctagon.Speed
