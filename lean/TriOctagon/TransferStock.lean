module
public import TriOctagon.TransferFlow

@[expose] public section
noncomputable section
namespace TriOctagon.EmptyLaunch
open PeriodicExchange OrbitSlope TentMetric ContinuousLinearMap Real
open scoped RealInnerProductSpace
variable {L : ℝ} [Fact (0 < L)]

open Concentration
namespace Dial
variable (d : Dial L)

def complement : Sample L →L[ℝ] Sample L := ContinuousLinearMap.id ℝ (Sample L) -
  (setLoad (L:=L) (F:=Two) (E:=Six)).comp (load (L:=L) (F:=Two) (E:=Six))

theorem norm_split (q : Sample L) : ‖q‖^2 = ‖complement q‖^2 + ‖load q‖^2 := by
  change ‖q‖^2 = ‖q - setLoad (load q)‖^2 + _
  have he (z : Two) : ‖(setLoad z : Sample L)‖^2 = ‖z‖^2 := by
    rw [← real_inner_self_eq_norm_sq,work_load]
    exact real_inner_self_eq_norm_sq z
  rw [norm_sub_sq_real,he,work_load,real_inner_self_eq_norm_sq]
  ring

def slots : Account (Sample L) where
  U := d.path.V
  H s := nativeStock (d.p.v (d.t s))
  O := ⟨fun x => ‖x‖,norm_nonneg,abs_norm_sub_norm_le⟩
  R := ⟨fun x => ‖load x‖,fun _ => norm_nonneg _,norm_slot
    (load (L:=L) (F:=Two) (E:=Six)).toLinearMap (fun x => by
      change ‖load x‖ ≤ ‖x‖
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      linarith [norm_split x,sq_nonneg ‖complement x‖])⟩
  C := ⟨fun x => ‖complement x‖,fun _ => norm_nonneg _,norm_slot
    (complement (L:=L)).toLinearMap (fun x => by
      change ‖complement x‖ ≤ ‖x‖
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      linarith [norm_split x,sq_nonneg ‖load x‖])⟩
  split := norm_split
  scale := d.p.n^2/(2*d.κ^2)
  pos := by have := d.p.hn; have hk := d.hk; positivity
  constant s := by
    have hn := d.p.hn
    have hk := d.hk
    change nativeStock (d.p.v (d.t s)) +
      d.p.n^2/(2*d.κ^2)*‖(d.κ/d.p.n) • out (d.p.v (d.t s))‖^2 = nativeStock (d.p.v (d.t 0))
    have h0 : d.t 0 = 0 := zero_div _
    rw [h0,d.p.initial,nativeStock,nativeStock,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
      out_norm,Mild.conserved (free_group _) (port d.p.B d.p.D d.p.n d.p.k) d.p.runs]
    have hs : ‖(setCore d.p.x : Sample L)‖^2 = ‖d.p.x‖^2 := by
      rw [← real_inner_self_eq_norm_sq,work_core]
      exact real_inner_self_eq_norm_sq _
    rw [hs]
    change _ = ‖d.p.x‖^2 / 2
    field_simp
    ring

theorem measured (s : ℝ) : Concentration.out d.slots s = d.p.energy (d.t s) ∧
    Concentration.receiver d.slots s = receiverStock (d.p.v (d.t s)) := by
  have hn := d.p.hn
  have hk := d.hk
  rw [Setup.energy_eq]
  constructor
  · change d.p.n^2/(2*d.κ^2)*‖(d.κ/d.p.n) • d.p.U (d.t s)‖^2 = _
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    field_simp
  · change d.p.n^2/(2*d.κ^2)*‖load ((d.κ/d.p.n) • d.p.U (d.t s))‖^2 = _
    have he : load (d.p.U (d.t s)) = load (d.p.v (d.t s)) := by
      rw [Setup.U,out_eq,map_sub,show load (setCore (core (d.p.v (d.t s))) : Sample L) = 0
        by rfl,sub_zero]
    rw [map_smul,he,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,receiverStock]
    field_simp

def amp := d.p.r/d.ω*‖d.p.F 0‖

def cert (q : ℝ) := sufficient d.path.a (d.path.u*TransferWindow.A d.path) q d.amp

theorem transfer {q : ℝ} (hq : 0 < q) (hu : q ≤ 1/5)
    (hf : 0 < ‖d.p.F 0‖) (hk : d.cert q ≤ d.κ) :
    let t := d.t π
    let t' := d.t (2*π)
    let E := d.p.energy t
    let R := receiverStock (d.p.v t)
    0 < R ∧ 0 < E ∧
    R/E ∈ Set.Icc (80/81) 1 ∧
    (nativeStock (d.p.v t')-nativeStock (d.p.v t))/E ∈ Set.Icc (80/81) 1 ∧
    receiverStock (d.p.v t')/R ∈ Set.Icc 0 (1/81) := by
  have hr := d.p.rp
  have ho := d.ho
  have hl : 0 < d.amp := by unfold amp; positivity
  have hp : d.ref π = (d.p.r/d.ω*2) • (setLoad (d.p.F 0) : Sample L) := by
    simp [ref]; ring_nf
  have hc : d.slots.C.read (d.ref π) = 0 := by
    change ‖complement (d.ref π)‖ = 0
    rw [hp,map_smul,show complement (setLoad (d.p.F 0) : Sample L) = 0 from sub_self _,
      smul_zero,norm_zero]
  have hz : d.slots.R.read (d.ref π) = 2*d.amp := by
    change ‖load (d.ref π)‖ = _
    rw [hp,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
    change d.p.r/d.ω*2*‖d.p.F 0‖ = _
    unfold amp
    ring
  have he : d.slots.O.read (d.ref (2*π)) = 0 := by
    change ‖d.ref (2*π)‖ = 0
    simp [ref]
  have hm := certificate d.slots (TransferWindow.window d.path) hq hu hl hk
    d.ref (fun _ => rfl) hc hz he
  rw [(d.measured π).1,(d.measured π).2,(d.measured (2*π)).2] at hm
  exact ⟨hm.1,hm.2.1,hm.2.2.1,hm.2.2.2.1,hm.2.2.2.2.1⟩

end Dial
end TriOctagon.EmptyLaunch
