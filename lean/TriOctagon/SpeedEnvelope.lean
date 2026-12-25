module

public import TriOctagon.Radial

/-! SIM05 denominator bounds, signed division and intersection in one centre. -/

@[expose] public section
noncomputable section
namespace TriOctagon.Speed

def top (p : Vec) := max |p 0| (max |p 1| |p 2|)
def floorNorm (p : Vec) := norm p / b (top p)
def roofNorm (p : Vec) := norm p / b (norm p / Real.sqrt 3)

theorem top_bound (p : Vec) (i : Fin 3) : |p i| ≤ top p := by
  fin_cases i <;> simp [top]

theorem top_nn (p : Vec) : 0 ≤ top p := (abs_nonneg _).trans (top_bound p 0)

theorem floor_bound (p : Vec) : floorNorm p ≤ norm (D p) := by
  apply le_of_sq_le_sq _ (norm_nn _)
  rw [floorNorm,div_pow,norm_sq,norm_sq,sq,sq,Finset.sum_div]
  apply Finset.sum_le_sum
  intro i _
  rw [D,d,div_pow]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos (b_pos (abs_nonneg _)) 2)
    (pow_le_pow_left₀ (b_pos (abs_nonneg _)).le
      (b_mono (abs_nonneg _) (top_bound p i)) 2)

private theorem tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    phi x ≤ phi y + rate y*(x-y) := by
  unfold rate
  rcases le_total x y with h|h
  · linarith only [(phi_secant hx h).1]
  · linarith only [(phi_secant hy h).2]

theorem roof_bound (p : Vec) : norm (D p) ≤ roofNorm p := by
  have hn := norm_nn p
  have hp : 0 < b (norm p / Real.sqrt 3) := b_pos (by positivity)
  apply le_of_sq_le_sq _ (div_nonneg hn hp.le)
  let m := norm p ^ 2 / 3
  have he : (∑ i, phi (p i ^2)) ≤ ∑ i : Fin 3, (phi m + rate m*(p i^2-m)) :=
    Finset.sum_le_sum fun i _ => tangent (sq_nonneg _) (by unfold m; positivity)
  simp only [phi_component,Finset.sum_add_distrib,← Finset.mul_sum,
    Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  have hm : ∑ i, p i^2 = (↑(3:ℕ):ℝ)*m := by
    unfold m
    rw [norm_sq,sq]
    push_cast
    ring
  rw [hm,sub_self,mul_zero,add_zero] at he
  have hr : Real.sqrt m = norm p / Real.sqrt 3 := by
    unfold m
    rw [Real.sqrt_div (sq_nonneg _) _,Real.sqrt_sq hn]
  rw [norm_sq,sq]
  apply he.trans_eq
  rw [phi,hr,div_pow]
  unfold m
  push_cast
  ring

def quotient (I : Band) (L U : ℝ) : Band :=
  ⟨min (I.lo/L) (I.lo/U),max (I.hi/L) (I.hi/U)⟩

theorem quotient_bound {I : Band} {x d L U : ℝ} (h : I.has x) (hp : 0 < L)
    (hl : L ≤ d) (hu : d ≤ U) : (quotient I L U).has (x/d) := by
  have hd := hp.trans_le hl
  have hv := hd.trans_le hu
  have hlo := mul_le_mul_of_nonneg_right h.1 hv.le
  have hhi := mul_le_mul_of_nonneg_right h.2 hv.le
  constructor
  · rcases le_total 0 I.lo with he|he
    · apply min_le_of_right_le
      rw [div_le_div_iff₀ hv hd]
      linarith only [hlo,mul_le_mul_of_nonneg_left hu he]
    · apply min_le_of_left_le
      rw [div_le_div_iff₀ hp hd]
      linarith only [mul_le_mul_of_nonneg_right h.1 hp.le,mul_le_mul_of_nonpos_left hl he]
  · rcases le_total 0 I.hi with he|he
    · apply le_max_of_le_left
      rw [div_le_div_iff₀ hd hp]
      linarith only [mul_le_mul_of_nonneg_right h.2 hp.le,mul_le_mul_of_nonneg_left hl he]
    · apply le_max_of_le_right
      rw [div_le_div_iff₀ hd hv]
      linarith only [hhi,mul_le_mul_of_nonpos_left hu he]

theorem quotient_nested {I J : Band} {L U : ℝ} (h : I.inside J) (hl : 0 < L) (hu : 0 < U) :
    (quotient I L U).inside (quotient J L U) := by
  exact ⟨min_le_min (div_le_div_of_nonneg_right h.1 hl.le) (div_le_div_of_nonneg_right h.1 hu.le),
    max_le_max (div_le_div_of_nonneg_right h.2 hl.le) (div_le_div_of_nonneg_right h.2 hu.le)⟩

private theorem capped {I J : Band} (h : I.inside J) (K : Band) :
    (I.cap K).inside (J.cap K) :=
  ⟨max_le_max h.1 le_rfl,min_le_min h.2 le_rfl⟩

def radialBand (fine : Bool) (p q : Vec) : Band :=
  if 0 < floorNorm p + floorNorm q then
    (quotient (numerator fine p q) (floorNorm p + floorNorm q) (roofNorm p + roofNorm q)).cap
      ⟨floorNorm p-roofNorm q,roofNorm p-floorNorm q⟩
  else ⟨0,0⟩

private theorem floor_nn (p : Vec) : 0 ≤ floorNorm p :=
  div_nonneg (norm_nn _) (b_pos (top_nn _)).le

private theorem zero_norm {p : Vec} (h : floorNorm p ≤ 0) : norm (D p) = 0 := by
  have hn : norm p = 0 := by
    have hm := (div_le_iff₀ (b_pos (top_nn p))).mp h
    linarith [norm_nn p]
  have hh := roof_bound p
  rw [roofNorm,hn,zero_div] at hh
  exact le_antisymm hh (norm_nn _)

theorem radial_enclosure (p q : Vec) (fine : Bool) :
    (radialBand fine p q).has (norm (D p)-norm (D q)) := by
  rw [radialBand]
  split
  next h =>
    have hl := add_le_add (floor_bound p) (floor_bound q)
    have hu := add_le_add (roof_bound p) (roof_bound q)
    have he := numerator_bounds p q
    have hn : (numerator fine p q).has (norm (D p)^2-norm (D q)^2) := by
      cases fine
      · exact he.1
      · exact he.2.1
    have hv := quotient_bound hn h hl hu
    rw [sq_sub_sq, mul_div_cancel_left₀ _ (h.trans_le hl).ne'] at hv
    exact Band.cap_has hv ⟨sub_le_sub (floor_bound p) (roof_bound q),
      sub_le_sub (roof_bound p) (floor_bound q)⟩
  next h =>
    have hp := zero_norm (p := p) (by linarith [floor_nn q])
    have hq := zero_norm (p := q) (by linarith [floor_nn p])
    simp [Band.has,hp,hq]

def centre (fine : Bool) (x y : Vec) :=
  (radialBand fine (profile x) (profile y)).cap (Band.symmetric (P x y))

theorem centre_bounds (x y : Vec) (fine : Bool) :
    (centre fine x y).has (norm (D x)-norm (D y)) ∧
    (centre fine x y).inside (Band.symmetric (P x y)) := by
  have he := radial_enclosure (profile x) (profile y) fine
  rw [norm_D_profile,norm_D_profile] at he
  exact ⟨Band.cap_has he (abs_le.mp (profile_bound x y)),le_max_right _ _,min_le_right _ _⟩

theorem centre_refines (x y : Vec) : (centre true x y).inside (centre false x y) := by
  apply capped
  unfold radialBand
  split
  next h =>
    apply capped
    exact quotient_nested (numerator_bounds _ _).2.2 h
      (h.trans_le (add_le_add ((floor_bound _).trans (roof_bound _))
        ((floor_bound _).trans (roof_bound _))))
  next => exact ⟨le_rfl,le_rfl⟩

def enclosure (fine : Bool) (x y : Block) :=
  Band.average (fun i => centre fine (x i) (y i))

theorem block_enclosure (fine : Bool) (x y : Block) :
    (enclosure fine x y).has (amount (D ∘ x)-amount (D ∘ y)) := by
  rw [show amount (D ∘ x) - amount (D ∘ y) = mean (fun i => norm (D (x i)) - norm (D (y i))) by
    simp [amount,mean,Finset.sum_sub_distrib,sub_div]]
  exact Band.average_has (fun i => (centre_bounds (x i) (y i) fine).1)

theorem full_variance {m : ℕ} (fine : Bool) (x : Fin m → Block) (ref : ℝ) :
    let y := fun i => amount (D ∘ x i)
    let L := spread (fun i j => (enclosure fine (x i) (x j)).lower)
    let U := spread (fun i j => (enclosure fine (x i) (x j)).upper)
    L ≤ variance y ∧ variance y ≤ U ∧
      (0 < ref-U → variance y < ref) ∧ (0 < L-ref → ref < variance y) :=
  variance_tests (fun i => amount (D ∘ x i)) (fun i j => enclosure fine (x i) (x j))
    (fun i j => block_enclosure fine (x i) (x j)) ref

end TriOctagon.Speed
