module

public import TriOctagon.CutDistance
public import Mathlib.Analysis.Calculus.LHopital
public import Mathlib.Tactic.FieldSimp

/-! Initial exchange from the port launch limit. The first-order observation limit
is the inherited strong-solution input. No port is held fixed in this argument. -/

@[expose] public section
noncomputable section
namespace TriOctagon.Route
open Filter Topology

abbrev Ports := Fin 2 → ℝ
def size (v : Ports) : ℝ := (v 0)^2 + (v 1)^2

structure Launch where
  η : ℝ
  κ : ℝ
  β : ℝ
  m : ℝ
  hη : 0 < η
  hκ : 0 < κ
  hβ : 0 < β
  hm : 0 < m
  f : Fin 2 → Signal
  y : Fin 2 → Signal
  z : Fin 2 → Signal
  debit : Signal
  source : ∀ i, Tendsto (f i) (𝓝[>] 0) (𝓝 (f i 0))
  observation : ∀ i, Tendsto (fun t => y i t / t) (𝓝[>] 0) (𝓝 (η*m*f i 0))
  empty : ∀ i, Tendsto (z i) (𝓝[>] 0) (𝓝 0)
  initial : Tendsto debit (𝓝[>] 0) (𝓝 0)
  receive : ∀ i, ∀ᶠ t in 𝓝[>] 0, HasDerivAt (z i) (κ/β * y i t) t
  supply : ∀ᶠ t in 𝓝[>] 0, HasDerivAt debit (η*(f 0 t*y 0 t + f 1 t*y 1 t)) t

def start (E : Launch) : Ports := fun i => E.f i 0
def storage (E : Launch) (t : ℝ) := E.β/2 * size (fun i => E.z i t)

private theorem quadratic {u d : Signal} {a : ℝ}
    (hu : Tendsto u (𝓝[>] 0) (𝓝 0)) (hd : ∀ᶠ t in 𝓝[>] 0, HasDerivAt u (d t) t)
    (hl : Tendsto (fun t => d t/t) (𝓝[>] 0) (𝓝 a)) :
    Tendsto (fun t => u t/t^2) (𝓝[>] 0) (𝓝 (a/2)) := by
  have hg : ∀ᶠ t : ℝ in 𝓝[>] 0, HasDerivAt (fun s => s^2) (2*t) t :=
    Eventually.of_forall fun t => by
      simpa [sq,two_mul] using! (hasDerivAt_id' t).mul (hasDerivAt_id' t)
  have hne : ∀ᶠ t : ℝ in 𝓝[>] 0, 2*t ≠ 0 :=
    eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) => by positivity
  have hz : Tendsto (fun t : ℝ => t^2) (𝓝[>] 0) (𝓝 0) := by
    have hi : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using hi.pow 2
  apply HasDerivAt.lhopital_zero_nhdsGT hd hg hne hu hz
  refine (hl.div_const 2).congr' (Eventually.of_forall fun t => ?_)
  ring

theorem receiver_state (E : Launch) (i : Fin 2) :
    Tendsto (fun t => E.z i t/t^2) (𝓝[>] 0) (𝓝 (E.η*E.κ*E.m/(2*E.β)*start E i)) := by
  have h := (E.observation i).const_mul (E.κ/E.β)
  have h' := quadratic (E.empty i) (d := fun t => E.κ/E.β * E.y i t) (E.receive i)
    (h.congr' (Eventually.of_forall fun t => by dsimp; ring))
  convert h' using 2
  unfold start
  ring

theorem native_debit (E : Launch) :
    Tendsto (fun t => E.debit t/t^2) (𝓝[>] 0) (𝓝 (E.η^2*E.m/2 * size (start E))) := by
  have h := (((E.source 0).mul (E.observation 0)).add
    ((E.source 1).mul (E.observation 1))).const_mul E.η
  have h' := quadratic E.initial (d := fun t => E.η*(E.f 0 t*E.y 0 t + E.f 1 t*E.y 1 t))
    E.supply (h.congr' (Eventually.of_forall fun t => by dsimp; ring))
  convert h' using 2
  unfold size start
  ring

theorem receiver_gain (E : Launch) :
    Tendsto (fun t => storage E t/t^4) (𝓝[>] 0)
      (𝓝 (E.η^2*E.κ^2*E.m^2/(8*E.β) * size (start E))) := by
  have h := (((receiver_state E 0).pow 2).add ((receiver_state E 1).pow 2)).const_mul (E.β/2)
  have he : (E.β/2)*((E.η*E.κ*E.m/(2*E.β)*start E 0)^2 +
      (E.η*E.κ*E.m/(2*E.β)*start E 1)^2) = E.η^2*E.κ^2*E.m^2/(8*E.β) * size (start E) := by
    have hp := E.hβ
    unfold size
    field_simp
    ring
  rw [he] at h
  apply h.congr'
  exact Eventually.of_forall fun t => by simp only [storage,size]; ring

theorem positive (E : Launch) (h : 0 < size (start E)) :
    ∃ δ > (0:ℝ), ∀ t ∈ Set.Ioo 0 δ, 0 < E.debit t ∧ 0 < storage E t := by
  have hp := E.hβ
  have hn := E.hη
  have hk := E.hκ
  have hm := E.hm
  have hd := (native_debit E).eventually (lt_mem_nhds (by positivity : (0:ℝ) < _))
  have hr := (receiver_gain E).eventually (lt_mem_nhds (by positivity : (0:ℝ) < _))
  obtain ⟨δ,hδ,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hd.and hr)
  refine ⟨δ,hδ,fun t ht => ?_⟩
  have ht' := ht.1
  obtain ⟨hx,hy⟩ := hsub ht
  exact ⟨(div_pos_iff_of_pos_right (by positivity : 0 < t^2)).mp hx,
    (div_pos_iff_of_pos_right (by positivity : 0 < t^4)).mp hy⟩

/-- A common interval for receiving and zero fields at both signs of a cut.
Using A = 0 specializes this to the nearest carrier point. -/
theorem before_arrival (E : Launch) (h : 0 < size (start E))
    {S : Supports} {F : ℝ → ℝ → ℝ} (hF : Supported S F) {c : ℝ} (hc : 0 < c) :
    ∃ δ > (0:ℝ), ∀ A ∈ Set.Icc 0 (S.L/2), 0 < gap S A →
      0 < min δ (gap S A/c) ∧ ∀ t ∈ Set.Ioo 0 (min δ (gap S A/c)),
        0 < E.debit t ∧ 0 < storage E t ∧
        ∀ x, |x| = A → characteristic F c x t = 0 ∧
          characteristic F (-c) x t = 0 ∧ power F c x t = 0 := by
  obtain ⟨δ,hδ,hpos⟩ := positive E h
  refine ⟨δ,hδ,fun A hA hg => ⟨lt_min hδ (div_pos hg hc),fun t ht => ?_⟩⟩
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp ht.2
  obtain ⟨hd,hr⟩ := hpos t ⟨ht.1,h₁⟩
  exact ⟨hd,hr,fun x hx => silent_pair hF (hx.trans_le hA.2) hc ht.1.le (by rwa [hx])⟩

end TriOctagon.Route
