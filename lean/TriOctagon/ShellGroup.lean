module

public import TriOctagon.Embedding
public import Mathlib.Data.Fintype.Perm

/-! All ambient Euclidean symmetries of the unlabelled surface.
No action on the faces or the seam segments is assumed. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Shell

abbrev Permutation := Equiv.Perm Panel

def Rigid (f : Point → Point) : Prop :=
  ∀ x y, distanceSq (f x) (f y) = distanceSq x y

def Symmetry (f : Point → Point) : Prop := Rigid f ∧ f '' surface = surface

def flipZ (b : Bool) (z : ℝ) := if b then -z else z

/-- Permute all three horizontal barycentric coordinates and
independently reflect the vertical coordinate. -/
def action (σ : Permutation) (b : Bool) (x : Point) : Point :=
  ((bary x (σ.symm 0)-bary x (σ.symm 2))/2,
   Real.sqrt 3*bary x (σ.symm 1)/2, flipZ b x.2.2)

theorem action_z (σ : Permutation) (b : Bool) (x : Point) :
    (action σ b x).2.2 = flipZ b x.2.2 := rfl

theorem action_bary (σ : Permutation) (b : Bool) (x : Point) (p : Panel) :
    bary (action σ b x) p = bary x (σ.symm p) := by
  have ht := σ.symm.sum_comp (bary x)
  rw [Fin.sum_univ_three, Fin.sum_univ_three, bary_sum] at ht
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have h3 := congrArg (fun r : ℝ => r*bary x (σ.symm 1)) h
  fin_cases p <;>
    change bary ((bary x (σ.symm 0) - bary x (σ.symm 2))/2,
        Real.sqrt 3 * bary x (σ.symm 1)/2, flipZ b x.2.2) _ = _ <;>
    simp only [bary] at ht h3 ⊢ <;> norm_num <;> linarith

theorem action_compose (σ τ : Permutation) (b c : Bool) (x : Point) :
    action σ b (action τ c x) = action (σ * τ) (b ^^ c) x := by
  apply bary_ext
  · intro p
    rw [action_bary,action_bary,action_bary]
    rfl
  · cases b <;> cases c <;> simp [action_z, flipZ]

theorem action_id (x : Point) : action 1 false x = x := by
  apply bary_ext
  · intro p
    rw [action_bary]
    rfl
  · rfl

theorem action_inverse (σ : Permutation) (b : Bool) (x : Point) :
    action σ b (action σ⁻¹ b x) = x := by
  rw [action_compose,mul_inv_cancel,Bool.xor_self,action_id]

theorem bary_dist (x y : Point) :
    distanceSq x y =
      (∑ p : Panel, (bary x p - bary y p)^2)/2 + (x.2.2-y.2.2)^2 := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  norm_num [Fin.sum_univ_three,distanceSq,bary]
  linear_combination -((x.2.1-y.2.1)^2/3)*h

theorem action_rigid (σ : Permutation) (b : Bool) : Rigid (action σ b) := by
  intro x y
  rw [bary_dist,bary_dist]
  simp only [action_bary,action_z]
  rw [σ.symm.sum_comp (fun p => (bary x p - bary y p)^2)]
  cases b <;> simp [flipZ]
  ring

theorem action_maps (σ : Permutation) (b : Bool) :
    Set.MapsTo (action σ b) surface surface := by
  intro x hx
  rw [surface_spec,floor_spec,roof_spec] at hx ⊢
  obtain ⟨⟨hn,p,hp⟩,hz,hb⟩ := hx
  have hab : |flipZ b x.2.2| = |x.2.2| := by cases b <;> simp [flipZ]
  simp only [action_bary, action_z, hab]
  exact ⟨⟨fun q => hn _,σ p,by rwa [Equiv.symm_apply_apply]⟩,hz,fun q => hb _⟩

theorem action_symmetry (σ : Permutation) (b : Bool) : Symmetry (action σ b) := by
  refine ⟨action_rigid σ b,Set.image_eq_iff_surjOn_mapsTo.mpr ⟨?_,action_maps σ b⟩⟩
  intro x hx
  exact ⟨_,action_maps σ⁻¹ b hx,action_inverse σ b x⟩

/-! Recover a face permutation from the unlabelled surface. -/

def middle (x y : Point) : Point :=
  ((x.1+y.1)/2,(x.2.1+y.2.1)/2,(x.2.2+y.2.2)/2)

theorem middle_unique (x y z : Point) :
    2*distanceSq x z + 2*distanceSq y z - distanceSq x y =
    4*distanceSq (middle x y) z := by
  unfold middle distanceSq
  simp only
  ring

theorem distance_zero {x y : Point} (h : distanceSq x y = 0) : x = y := by
  unfold distanceSq at h
  have a := sq_nonneg (x.1-y.1)
  have b := sq_nonneg (x.2.1-y.2.1)
  have c := sq_nonneg (x.2.2-y.2.2)
  exact Prod.ext (by nlinarith) (Prod.ext (by nlinarith) (by nlinarith))

theorem rigid_middle {f : Point → Point} (hf : Rigid f) (x y : Point) :
    f (middle x y) = middle (f x) (f y) := by
  symm
  apply distance_zero
  have h := middle_unique (f x) (f y) (f (middle x y))
  rw [hf, hf, hf, middle_unique] at h
  simpa [distanceSq] using h.symm

theorem panel_middle (p : Panel) (u z : ℝ) :
    middle (panel p u z) (panel p (-u) (-z)) = panel p 0 0 := by
  fin_cases p <;> norm_num [middle, panel] <;> first | ring1 | constructor <;> ring

theorem bary_middle (x y : Point) (p : Panel) :
    bary (middle x y) p = (bary x p + bary y p)/2 := by
  fin_cases p <;> norm_num [bary,middle] <;> ring

theorem centre_mem (p : Panel) : panel p 0 0 ∈ faceSet p :=
  ⟨0,0,by norm_num [inOctagon]; linarith [side_bounds.1],rfl⟩

theorem centre_only {p q : Panel} (h : panel p 0 0 ∈ faceSet q) : q = p := by
  have hz := ((face_spec _ _).mp h).1
  obtain ⟨_,h1,h2,_⟩ := panel_coord p 0 0
  rcases three_cases p q with hq|hq|hq
  · exact hq
  · rw [hq] at hz
    linarith
  · rw [hq] at hz
    linarith

theorem maps_face {f : Point → Point} (hf : Symmetry f)
    (p q : Panel) (h : f (panel p 0 0) ∈ faceSet q) : Set.MapsTo f (faceSet p) (faceSet q) := by
  rintro _ ⟨u,z,hu,rfl⟩
  have hm := (Set.image_eq_iff_surjOn_mapsTo.mp hf.2).2
  have h1 := (surface_spec _).mp (hm ⟨p,u,z,hu,rfl⟩)
  have h2 := (surface_spec _).mp (hm ⟨p,-u,-z,by simpa [inOctagon] using hu,rfl⟩)
  have hn := ((floor_spec _).mp h1.1).1 q
  have hp := ((floor_spec _).mp h2.1).1 q
  have he := ((face_spec _ _).mp h).1
  rw [← panel_middle p u z, rigid_middle hf.1, bary_middle] at he
  exact (face_spec _ _).mpr ⟨by linarith,h1⟩

theorem permutes_faces {f : Point → Point} (hf : Symmetry f) :
    ∃ σ : Permutation, ∀ p, Set.MapsTo f (faceSet p) (faceSet (σ p)) := by
  obtain ⟨hs,hm⟩ := Set.image_eq_iff_surjOn_mapsTo.mp hf.2
  have he (p : Panel) : ∃ q : Panel, f (panel p 0 0) ∈ faceSet q := hm ⟨p,centre_mem p⟩
  choose g hg using he
  have hsur : Function.Surjective g := by
    intro q
    obtain ⟨x,⟨p,hp⟩,hx⟩ := hs ⟨q,centre_mem q⟩
    exact ⟨p,centre_only (hx ▸ maps_face hf p _ (hg p) hp)⟩
  exact ⟨Equiv.ofBijective g ⟨Finite.injective_iff_surjective.mpr hsur, hsur⟩,
    fun p => maps_face hf p _ (hg p)⟩

/-! Face-fixing isometries are determined by the six seam ends. -/

def FixesFaces (f : Point → Point) : Prop :=
  ∀ p, Set.MapsTo f (faceSet p) (faceSet p)

theorem on_seam {f : Point → Point} (hf : FixesFaces f)
    (p : Panel) (z : ℝ) (hz : |z| ≤ side/2) :
    ∃ t, |t| ≤ side/2 ∧ f (seamPoint p z) = seamPoint p t := by
  have h := (seam_iff p _).mpr ⟨z,hz,rfl⟩
  exact (seam_iff p _).mp ⟨hf _ h.1,hf _ h.2⟩

theorem seam_distance (p q : Panel) (u v : ℝ) :
    distanceSq (seamPoint p u) (seamPoint q v) =
      (if p = q then 0 else 1) + (u-v)^2 := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  fin_cases p <;> fin_cases q <;> norm_num [seamPoint,panel,distanceSq] <;>
    first | ring1 | linear_combination h/4

theorem seam_sign {f : Point → Point} (hf : FixesFaces f) (hr : Rigid f) :
    ∃ b, ∀ p : Panel,
      f (seamPoint p (side/2)) = seamPoint p (flipZ b (side/2)) ∧
      f (seamPoint p (-(side/2))) = seamPoint p (flipZ b (-(side/2))) := by
  have hp : |side/2| ≤ side/2 := (abs_of_pos (half_pos side_bounds.1)).le
  have hn : |-(side/2)| ≤ side/2 := by rw [abs_neg]; exact hp
  obtain ⟨u,hu,eu⟩ := on_seam hf 0 _ hp
  obtain ⟨v,hv,ev⟩ := on_seam hf 0 _ hn
  have he := hr (seamPoint 0 (side/2)) (seamPoint 0 (-(side/2)))
  rw [eu,ev,seam_distance,seam_distance,add_right_inj] at he
  have hb : ∃ b, u = flipZ b (side/2) ∧ v = flipZ b (-(side/2)) := by
    obtain ⟨h1,h2⟩ := abs_le.mp hu
    obtain ⟨h3,h4⟩ := abs_le.mp hv
    have hfct : (u-v-side)*(u-v+side) = 0 := by linear_combination he
    rcases mul_eq_zero.mp hfct with h|h
    · exact ⟨false,by simp [flipZ]; constructor <;> linarith⟩
    · exact ⟨true,by simp [flipZ]; constructor <;> linarith⟩
  obtain ⟨b,rfl,rfl⟩ := hb
  refine ⟨b,fun p => ?_⟩
  have transfer (z : ℝ) (hz : |z| ≤ side/2)
      (he : f (seamPoint 0 z) = seamPoint 0 (flipZ b z)) :
      f (seamPoint p z) = seamPoint p (flipZ b z) := by
    obtain ⟨t,_,ht⟩ := on_seam hf p z hz
    have h := hr (seamPoint p z) (seamPoint 0 z)
    rw [ht,he,seam_distance,seam_distance,add_right_inj,sub_self] at h
    rw [ht,show t = flipZ b z by nlinarith]
  exact ⟨transfer _ hp eu,transfer _ hn ev⟩

/-- Three non-collinear upper endpoints and one lower endpoint suffice. -/
theorem trilateration (x y : Point)
    (upperEq : ∀ p, distanceSq x (seamPoint p (side/2)) =
      distanceSq y (seamPoint p (side/2)))
    (lowerEq : distanceSq x (seamPoint 0 (-(side/2))) =
      distanceSq y (seamPoint 0 (-(side/2)))) : x = y := by
  have h0 := upperEq 0
  have h1 := upperEq 1
  have h2 := upperEq 2
  norm_num [distanceSq,seamPoint,panel] at h0 h1 h2 lowerEq
  have hx : x.1 = y.1 := by linarith
  have hy : x.2.1 = y.2.1 := by
    apply mul_left_cancel₀ (by positivity : Real.sqrt 3 ≠ 0)
    linarith
  have hz : x.2.2 = y.2.2 := by
    apply mul_left_cancel₀ side_bounds.1.ne'
    linarith
  exact Prod.ext hx (Prod.ext hy hz)

theorem action_seam (b : Bool) (p : Panel) (z : ℝ) :
    action 1 b (seamPoint p z) = seamPoint p (flipZ b z) := by
  apply bary_ext
  · intro q
    rw [action_bary]
    change bary (seamPoint p z) q = _
    fin_cases p <;> fin_cases q <;> rfl
  · rw [action_z,(seam_coord _ _).2.2.2,(seam_coord _ _).2.2.2]

theorem stabilizer {f : Point → Point} (hf : FixesFaces f) (hr : Rigid f) :
    ∃ b, f = action 1 b := by
  obtain ⟨b,hb⟩ := seam_sign hf hr
  refine ⟨b,?_⟩
  funext x
  have h (p : Panel) (z : ℝ) (he : f (seamPoint p z) = seamPoint p (flipZ b z)) :
      distanceSq (action 1 b (f x)) (seamPoint p z) = distanceSq x (seamPoint p z) := by
    have hs := action_rigid 1 b (f x) (f (seamPoint p z))
    rw [hr,he,action_seam,show flipZ b (flipZ b z) = z by cases b <;> simp [flipZ]] at hs
    exact hs
  have ht := trilateration (action 1 b (f x)) x
    (fun p => h p _ (hb p).1) (h 0 _ (hb 0).2)
  conv_rhs => rw [← ht, action_compose, mul_one, Bool.xor_self, action_id]

theorem action_face (σ : Permutation) (b : Bool) (p : Panel) :
    Set.MapsTo (action σ b) (faceSet p) (faceSet (σ p)) := by
  intro x hx
  apply (face_spec _ _).mpr
  exact ⟨by rw [action_bary,Equiv.symm_apply_apply]; exact ((face_spec _ _).mp hx).1,
    (surface_spec _).mp (action_maps σ b ⟨p,hx⟩)⟩

theorem classification (f : Point → Point) :
    Symmetry f ↔ ∃ σ b, f = action σ b := by
  constructor
  · intro hf
    obtain ⟨σ,hσ⟩ := permutes_faces hf
    have hfix : FixesFaces (action σ⁻¹ false ∘ f) := by
      intro p x hx
      have he := action_face σ⁻¹ false (σ p) (hσ p hx)
      change action σ⁻¹ false (f x) ∈ faceSet (σ.symm (σ p)) at he
      rwa [Equiv.symm_apply_apply] at he
    have hr : Rigid (action σ⁻¹ false ∘ f) := by
      intro x y
      exact (action_rigid σ⁻¹ false _ _).trans (hf.1 x y)
    obtain ⟨b,hb⟩ := stabilizer hfix hr
    refine ⟨σ,b,?_⟩
    funext x
    have h := congrArg (action σ false) (congrFun hb x)
    simpa only [Function.comp_apply,action_inverse,action_compose,mul_one,
      Bool.false_xor,mul_inv_cancel,action_id] using h
  · rintro ⟨σ,b,rfl⟩
    exact action_symmetry σ b

theorem action_unique {σ τ : Permutation} {b c : Bool} (h : action σ b = action τ c) :
    σ = τ ∧ b = c := by
  constructor
  · apply Equiv.ext
    intro p
    have h1 := action_face σ b p (centre_mem p)
    rw [h] at h1
    have h2 := action_face τ⁻¹ c (σ p) h1
    have hi : action τ⁻¹ c (action τ c (panel p 0 0)) = panel p 0 0 := by
      rw [action_compose,inv_mul_cancel,Bool.xor_self,action_id]
    rw [hi] at h2
    have hj : τ.symm (σ p) = p := centre_only h2
    exact (τ.symm_apply_eq).mp hj
  · have he : flipZ b 1 = flipZ c 1 :=
      congrArg (fun x : Point => x.2.2) (congrFun h (0,0,1))
    cases b <;> cases c <;> first | rfl | norm_num [flipZ] at he

/-- The direct product in explicit coordinates. The first factor
composes permutations of three faces and the second uses XOR. -/
def symmetryEquiv : (Permutation × Bool) ≃ {f : Point → Point // Symmetry f} :=
  Equiv.ofBijective (fun a => ⟨action a.1 a.2, action_symmetry _ _⟩) (by
    constructor
    · intro a b h
      obtain ⟨h1,h2⟩ := action_unique (congrArg Subtype.val h)
      exact Prod.ext h1 h2
    · rintro ⟨f,hf⟩
      obtain ⟨σ,b,rfl⟩ := (classification f).mp hf
      exact ⟨(σ,b),rfl⟩)

theorem symmetry_order : Nat.card {f : Point → Point // Symmetry f} = 12 := by
  rw [← Nat.card_congr symmetryEquiv,Nat.card_eq_fintype_card,
    Fintype.card_prod,Fintype.card_perm]
  norm_num [Panel,Nat.factorial]

/-! Match the direct-product description to the three spatial generators. -/

def cycleFaces : Permutation := Equiv.addRight 1
def reverseFaces : Permutation :=
  ⟨fun p => 2-p,fun p => 2-p,by intro p; simp,by intro p; simp⟩

theorem generator_horizontal : reflectHorizontal = action 1 true := by
  funext x
  apply bary_ext
  · intro p
    rw [action_bary]
    fin_cases p <;> rfl
  · rfl

theorem generator_vertical : reflectVertical = action reverseFaces false := by
  funext x
  apply bary_ext
  · intro p
    rw [action_bary]
    change _ = bary x (2-p)
    fin_cases p <;> norm_num [bary,reflectVertical]
    ring
  · rfl

theorem generator_rotation : rotateC3 = action cycleFaces false := by
  funext x
  apply bary_ext
  · intro p
    rw [action_bary]
    have hs : cycleFaces.symm p = p-1 := by fin_cases p <;> rfl
    rw [hs]
    have h := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
    fin_cases p <;> norm_num [bary,rotateC3,turn,axis] <;>
      ring_nf <;> norm_num [h] <;> ring
  · simp [rotateC3,turn,axis,action_z,flipZ]

theorem six_face_permutations (σ : Permutation) :
    σ = 1 ∨ σ = cycleFaces ∨ σ = cycleFaces * cycleFaces ∨
    σ = reverseFaces ∨ σ = cycleFaces * reverseFaces ∨
    σ = cycleFaces * cycleFaces * reverseFaces := by
  have six : ∀ i j : Panel, i ≠ j →
      (i=0 ∧ j=1) ∨ (i=1 ∧ j=2) ∨ (i=2 ∧ j=0) ∨
      (i=2 ∧ j=1) ∨ (i=0 ∧ j=2) ∨ (i=1 ∧ j=0) := by decide
  have ext2 (τ : Permutation) (h0 : σ 0 = τ 0) (h1 : σ 1 = τ 1) : σ = τ := by
    apply Equiv.ext
    intro p
    have h : ∀ i j k r : Panel, i ≠ j → k ≠ i → k ≠ j → r ≠ i → r ≠ j → k = r := by
      decide
    fin_cases p
    · exact h0
    · exact h1
    · apply h (σ 0) (σ 1)
      · exact σ.injective.ne (by decide)
      · exact σ.injective.ne (by decide)
      · exact σ.injective.ne (by decide)
      · rw [h0]; exact τ.injective.ne (by decide)
      · rw [h1]; exact τ.injective.ne (by decide)
  rcases six (σ 0) (σ 1) (σ.injective.ne (by decide)) with h|h|h|h|h|h
  · exact Or.inl (ext2 _ h.1 h.2)
  · exact Or.inr (Or.inl (ext2 _ h.1 h.2))
  · exact Or.inr (Or.inr (Or.inl (ext2 _ h.1 h.2)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (ext2 _ h.1 h.2))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ext2 _ h.1 h.2)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (ext2 _ h.1 h.2)))))

/-! The vertex-only version is a separate inference. The six seam
endpoints have no other vertex closer than a side. Each other vertex
has a partner across a notch at distance squared side²/2. -/

def vertexSet : Set Point := {x | ∃ p i, x = atCorner p i}

theorem vertexSet_labels (x : Point) :
    x ∈ vertexSet ↔ ∃ i : Fin 18, x = welded i.val := by
  constructor
  · rintro ⟨p,i,rfl⟩
    exact ⟨⟨_,label_range p i⟩,welded_realization p i⟩
  · rintro ⟨i,rfl⟩
    have surj : ∀ j : Fin 18, ∃ p : Panel, ∃ k : Corner, label p k = j.val := by decide
    obtain ⟨p,k,h⟩ := surj i
    exact ⟨p,k,by rw [welded_realization,h]⟩

def IsTip (x : Point) : Prop := ∃ p z, |z| = side/2 ∧ x = seamPoint p z

theorem tip_vertex {x : Point} (h : IsTip x) : x ∈ vertexSet := by
  obtain ⟨p,z,hz,rfl⟩ := h
  rcases le_total 0 z with h|h
  · rw [abs_of_nonneg h] at hz
    exact ⟨p,4,by rw [hz]; rfl⟩
  · rw [abs_of_nonpos h] at hz
    exact ⟨p,3,by rw [show z = -side/2 by linarith]; rfl⟩

private theorem on_face_distance (p : Panel) (u z : ℝ)
    (hu : |u| = 1/2) (hz : |z| = side/2) (i : Corner) :
    panel p u z = atCorner p i ∨ side^2 ≤ distanceSq (panel p u z) (atCorner p i) := by
  rw [atCorner,panel_isometry]
  have hs : side^2 + 2*side = 1 := by
    unfold side
    linear_combination Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hb := side_bounds.2
  have hp := side_bounds.1
  have uh : u = 1/2 ∨ u = -(1/2) := by
    rcases le_total 0 u with h|h
    · exact Or.inl ((abs_of_nonneg h).symm.trans hu)
    · right; rw [abs_of_nonpos h] at hu; linarith
  have zh : z = side/2 ∨ z = -(side/2) := by
    rcases le_total 0 z with h|h
    · exact Or.inl ((abs_of_nonneg h).symm.trans hz)
    · right; rw [abs_of_nonpos h] at hz; linarith
  rcases uh with rfl|rfl <;> rcases zh with rfl|rfl <;> fin_cases i <;>
    norm_num [corner,neg_div] <;> right <;> nlinarith [abs_of_pos hp]

private theorem opposite_distance (p : Panel) (u z t : ℝ) :
    distanceSq (seamPoint p z) (panel (p+2) u t) = 3/4+u^2+(z-t)^2 := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  fin_cases p <;> norm_num [distanceSq,seamPoint,panel] <;>
    ring_nf <;> norm_num [h] <;> ring

theorem tip_isolated {x y : Point} (hx : IsTip x) (hy : y ∈ vertexSet) :
    x = y ∨ side^2 ≤ distanceSq x y := by
  obtain ⟨p,z,hz,rfl⟩ := hx
  obtain ⟨q,i,rfl⟩ := hy
  rcases three_cases p q with rfl|rfl|rfl
  · exact on_face_distance _ _ _ (by norm_num) hz i
  · rw [seam_other]
    exact on_face_distance _ _ _ (by norm_num) hz i
  · right
    rw [atCorner, opposite_distance]
    have hb : side < 1/2 := by unfold side; linarith [sqrt2_bounds.2]
    nlinarith [side_bounds.1,sq_nonneg (corner i).1, sq_nonneg (z-(corner i).2)]

private theorem notch_distance (p : Panel) (z : ℝ) :
    distanceSq (panel p (side/2) z) (panel (p+1) (-side/2) z) = side^2/2 := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have hs : side^2 + 2*side = 1 := by
    unfold side
    linear_combination Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  fin_cases p <;> norm_num [distanceSq,panel] <;>
    ring_nf <;> norm_num [h] <;> linear_combination -hs/4

theorem isolated_tip (x : Point) (hx : x ∈ vertexSet)
    (h : ∀ y ∈ vertexSet, x = y ∨ side^2 ≤ distanceSq x y) : IsTip x := by
  have bad (p : Panel) (z : ℝ)
      (hy : panel p (side/2) z ∈ vertexSet) (hw : panel (p+1) (-side/2) z ∈ vertexSet)
      (he : x = panel p (side/2) z ∨ x = panel (p+1) (-side/2) z) : False := by
    let y := panel p (side/2) z
    let w := panel (p+1) (-side/2) z
    have hh : y = w ∨ side^2 ≤ distanceSq y w := by
      rcases he with he|he
      · rw [← show x = y from he]
        exact h w hw
      · rw [← show x = w from he]
        have hs : distanceSq y x = distanceSq x y := by unfold distanceSq; ring
        rw [hs,eq_comm]
        exact h y hy
    have hd : distanceSq y w = side^2/2 := notch_distance p z
    have hs := sq_pos_of_pos side_bounds.1
    rcases hh with e|e
    · rw [e] at hd
      simp [distanceSq] at hd
      linarith [side_bounds.1]
    · linarith
  have hp (p : Panel) : p-1+1 = p := by simp
  have ha : |side/2| = side/2 := abs_of_pos (half_pos side_bounds.1)
  have hb : |(-side/2)| = side/2 := by rw [neg_div,abs_neg,ha]
  obtain ⟨p,i,rfl⟩ := hx
  fin_cases i
  · exact ⟨p-1,_,hb,by rw [seam_other,hp]; rfl⟩
  · exact False.elim (bad (p-1) (-1/2) ⟨_,2,rfl⟩ ⟨_,1,rfl⟩ (Or.inr (by rw [hp]; rfl)))
  · exact False.elim (bad p (-1/2) ⟨_,2,rfl⟩ ⟨_,1,rfl⟩ (Or.inl rfl))
  · exact ⟨p,_,hb,rfl⟩
  · exact ⟨p,_,ha,rfl⟩
  · exact False.elim (bad p (1/2) ⟨_,5,rfl⟩ ⟨_,6,rfl⟩ (Or.inl rfl))
  · exact False.elim (bad (p-1) (1/2) ⟨_,5,rfl⟩ ⟨_,6,rfl⟩ (Or.inr (by rw [hp]; rfl)))
  · exact ⟨p-1,_,ha,by rw [seam_other,hp]; rfl⟩

theorem action_vertices (σ : Permutation) (b : Bool) :
    Set.MapsTo (action σ b) vertexSet vertexSet := by
  have hr : Set.MapsTo (action cycleFaces false) vertexSet vertexSet := by
    rw [← generator_rotation]
    rintro _ ⟨p,i,rfl⟩
    exact ⟨p+1,i,rotate_panel _ _ _⟩
  have hv : Set.MapsTo (action reverseFaces false) vertexSet vertexSet := by
    rw [← generator_vertical]
    rintro _ ⟨p,i,rfl⟩
    exact ⟨_,_,vertical_corner _ _⟩
  have hh : Set.MapsTo (action 1 b) vertexSet vertexSet := by
    cases b
    · intro x hx
      rwa [action_id]
    · rw [← generator_horizontal]
      rintro _ ⟨p,i,rfl⟩
      exact ⟨_,_,horizontal_corner _ _⟩
  have hc {s t : Permutation} {b : Bool}
      (hs : Set.MapsTo (action s false) vertexSet vertexSet)
      (ht : Set.MapsTo (action t b) vertexSet vertexSet) :
      Set.MapsTo (action (s*t) b) vertexSet vertexSet := by
    intro x hx
    simpa only [action_compose,Bool.false_xor] using hs (ht hx)
  have h : Set.MapsTo (action σ false) vertexSet vertexSet := by
    rcases six_face_permutations σ with rfl|rfl|rfl|rfl|rfl|rfl
    · intro x hx; rwa [action_id]
    · exact hr
    · exact hc hr hr
    · exact hv
    · exact hc hr hv
    · exact hc (hc hr hr) hv
  simpa only [mul_one] using hc h hh

theorem tip_permutation {f : Point → Point} (hr : Rigid f) (hv : f '' vertexSet = vertexSet) :
    ∃ τ : Permutation, ∃ b, ∀ p : Panel,
      f (seamPoint p (side/2)) = seamPoint (τ p) (flipZ b (side/2)) ∧
      f (seamPoint p (-(side/2))) = seamPoint (τ p) (flipZ b (-(side/2))) := by
  obtain ⟨hs,hm⟩ := Set.image_eq_iff_surjOn_mapsTo.mp hv
  have ht (x : Point) (hx : IsTip x) : IsTip (f x) := by
    apply isolated_tip _ (hm (tip_vertex hx))
    intro y hy
    obtain ⟨z,hz,rfl⟩ := hs hy
    rw [hr]
    exact (tip_isolated hx hz).imp (congrArg f) id
  have ha : |side/2| = side/2 := abs_of_pos (half_pos side_bounds.1)
  have hb : |-(side/2)| = side/2 := by rw [abs_neg,ha]
  have hu (p : Panel) := ht _ ⟨p,_,ha,rfl⟩
  unfold IsTip at hu
  choose g z hz using hu
  have hdist (p q : Panel) :
      (if g p = g q then (0:ℝ) else 1) + (z p - z q)^2 =
      (if p = q then 0 else 1) := by
    have h := hr (seamPoint p (side/2)) (seamPoint q (side/2))
    rw [(hz p).2,(hz q).2,seam_distance,seam_distance,sub_self] at h
    simpa using h
  have hsl : side^2 < 1 := by nlinarith [side_bounds.1,side_bounds.2]
  have hg : Function.Injective g := by
    intro p q he
    by_contra hn
    have h := hdist p q
    rw [ite_eq_left he,ite_eq_right hn] at h
    have hp := abs_le.mp (hz p).1.le
    have hq := abs_le.mp (hz q).1.le
    have hl : |z p - z q| ≤ side := abs_le.mpr ⟨by linarith,by linarith⟩
    nlinarith [sq_le_sq.mpr (hl.trans (le_abs_self _))]
  have he (p : Panel) : z p = z 0 := by
    have h := hdist p 0
    simp only [hg.eq_iff] at h
    nlinarith
  have hsign : ∃ b, z 0 = flipZ b (side/2) := by
    have h := (hz 0).1
    rcases le_total 0 (z 0) with ha|ha
    · exact ⟨false,(abs_of_nonneg ha).symm.trans h⟩
    · rw [abs_of_nonpos ha] at h
      exact ⟨true,by simp [flipZ]; linarith⟩
  obtain ⟨b,hsign⟩ := hsign
  refine ⟨Equiv.ofBijective g ⟨hg,Finite.injective_iff_surjective.mp hg⟩, b, fun p => ?_⟩
  have hp := (hz p).2
  rw [he,hsign] at hp
  refine ⟨hp,?_⟩
  obtain ⟨q,t,ht,eq⟩ := ht _ ⟨p,_,hb,rfl⟩
  have hd := hr (seamPoint p (side/2)) (seamPoint p (-(side/2)))
  rw [hp,eq,seam_distance,seam_distance,ite_eq_left rfl] at hd
  have hq : g p = q := by
    by_contra hn
    rw [ite_eq_right hn] at hd
    nlinarith [sq_nonneg (flipZ b (side/2)-t)]
  rw [ite_eq_left hq] at hd
  have ht2 : t^2 = (side/2)^2 := by rw [← sq_abs, ht]
  have heq : t = flipZ b (-(side/2)) := by
    cases b <;> simp [flipZ] at hd ⊢ <;> nlinarith
  change _ = seamPoint (g p) _
  rw [eq,hq,heq]

theorem action_permuted_seam (τ : Permutation) (b : Bool) (p : Panel) (z : ℝ) :
    let r : Permutation := Equiv.addRight 2
    action (r * τ * r⁻¹) b (seamPoint p z) = seamPoint (τ p) (flipZ b z) := by
  intro r
  let σ := r * τ * r⁻¹
  have hr : σ (p+2) = τ p+2 := by
    change (r * τ * r⁻¹) (r p) = r (τ p)
    simp
  have hc (j i : Panel) (u : ℝ) :
      bary (seamPoint j u) i = if i = j+2 then 1 else 0 := by
    obtain ⟨ha,hb,hc,_⟩ := seam_coord j u
    have hn : ∀ k : Panel, k ≠ k+2 ∧ k+1 ≠ k+2 := by decide
    rcases three_cases j i with he|he|he
    · rw [he,ha,ite_eq_right (hn j).1]
    · rw [he,hb,ite_eq_right (hn j).2]
    · rw [he,hc,ite_eq_left rfl]
  apply bary_ext
  · intro i
    rw [action_bary,hc,hc]
    change (if σ.symm i = p+2 then (1:ℝ) else 0) = _
    simp only [σ.symm_apply_eq,hr]
  · rw [action_z,(seam_coord _ _).2.2.2,(seam_coord _ _).2.2.2]

theorem vertex_symmetry_iff (f : Point → Point) :
    Rigid f ∧ f '' vertexSet = vertexSet ↔ Symmetry f := by
  constructor
  · rintro ⟨hr,hv⟩
    obtain ⟨τ,b,hτ⟩ := tip_permutation hr hv
    let r : Permutation := Equiv.addRight 2
    let σ := r * τ * r⁻¹
    have hse (p : Panel) (z : ℝ) : action σ b (seamPoint p z) =
        seamPoint (τ p) (flipZ b z) := action_permuted_seam τ b p z
    apply (classification f).mpr
    refine ⟨σ,b,?_⟩
    funext x
    have h (p : Panel) (z : ℝ) (he : f (seamPoint p z) = seamPoint (τ p) (flipZ b z)) :
        distanceSq (action σ⁻¹ b (f x)) (seamPoint p z) = distanceSq x (seamPoint p z) := by
      have hh := action_rigid σ⁻¹ b (f x) (f (seamPoint p z))
      rw [hr,he,← hse,action_compose, inv_mul_cancel, Bool.xor_self,action_id] at hh
      exact hh
    have ht := trilateration (action σ⁻¹ b (f x)) x
      (fun p => h p _ (hτ p).1) (h 0 _ (hτ 0).2)
    conv_rhs => rw [← ht,action_inverse]
  · intro hf
    obtain ⟨σ,b,rfl⟩ := (classification f).mp hf
    refine ⟨hf.1,Set.image_eq_iff_surjOn_mapsTo.mpr ⟨?_,action_vertices σ b⟩⟩
    intro x hx
    exact ⟨_,action_vertices σ⁻¹ b hx,action_inverse σ b x⟩

end TriOctagon.Shell
