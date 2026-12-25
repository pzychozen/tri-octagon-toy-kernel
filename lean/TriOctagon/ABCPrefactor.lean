module

public import TriOctagon.ABCAxial

/-! Paper G (Wscale). Leading norm on the actual positive germ
and a certified decimal enclosure at this host. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ABC
open FlipArithmetic Filter Topology Readouts
open Strip (V)

def prefactor (u : U) := Real.sqrt ((val u FlipJet.wx ^ 2 + val u FlipJet.wy ^ 2) *
  (slope u / val u FlipJet.c))

def prefactorExpr : E :=
  ((FlipJet.wx * FlipJet.wx + FlipJet.wy * FlipJet.wy) *
    (9 * FlipJet.m₁ / FlipJet.c)).sqrt

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem prefactor_cert : cert prefactorExpr 250000753670000 250000753680000 := by
  decide +kernel

theorem prefactor_bound {u : U} (hu : Host u) :
    25.000075367 < prefactor u ∧ prefactor u < 25.000075368 := by
  have hp : val u prefactorExpr = prefactor u := by
    change Real.sqrt (val u ((_ + _) * (_ / _))) = _
    rw [val_mul,val_add,val_mul,val_mul,val_div,val_mul,val_nat]
    norm_num [prefactor,slope,sq]
  have he := bound hu prefactor_cert
  rw [hp] at he
  norm_num at he ⊢
  exact he

theorem Germ.scale_axial {u : U} {s : ℝ → V} {b : ℝ → ℝ}
    (hs : Germ u s) (hu : Host u) (hb : PositiveLift s b) :
    Tendsto (fun μ => Real.sqrt (axialSq (channel u s (b μ))) / Real.sqrt μ)
      (𝓝[>] 0) (𝓝 (prefactor u)) := by
  obtain ⟨hx,hy,_⟩ := hs.leading
  have h := (((hx.ratio.comp hb.tends).pow 2).add ((hy.ratio.comp hb.tends).pow 2)).mul
    (hs.amplitude hu hb)
  apply h.sqrt.congr'
  filter_upwards [hb.tends.eventually self_mem_nhdsWithin] with μ hμ
  have hp : 0 < b μ := hμ
  simp only [axialSq,Function.comp_apply]
  rw [← Real.sqrt_div (by positivity)]
  congr 1
  rw [div_pow,div_pow,← add_div,← mul_div_assoc,div_mul_cancel₀ _ (pow_pos hp 2).ne']

end TriOctagon.ABC
