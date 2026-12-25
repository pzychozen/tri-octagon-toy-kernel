module

public import TriOctagon.FadingDrive

/-! Exact endpoints of the advancing, unreset clock. -/

@[expose] public section
noncomputable section
namespace TriOctagon.Fading
open Filter Topology

def orbit (α : ℝ) (x : Point) : ℕ → Point
  | 0 => x
  | n+1 => advance α n (orbit α x n)
def Admissible (α : ℝ) (x : Point) := 0 < ‖(x + delta α x 0).1‖

def radialError (p : Point) := ‖mer p-target‖

theorem off_axis {p : Point} (h : On p) (α : ℝ) (n : ℕ) :
    2/5 ≤ ‖(p + delta α p n).1‖ := by
  have he := (radial_le _).trans (delta_le α p n).1
  have ht := norm_sub_norm_le p.1 (-(delta α p n).1)
  rw [norm_neg,sub_neg_eq_add] at ht
  change _ ≤ ‖p.1 + (delta α p n).1‖
  linarith only [ht,he,h.1]

theorem on_orbit {α : ℝ} {x : Point} (hx : Admissible α x) (n : ℕ) :
    On (orbit α x (n+1)) := by
  induction n with
  | zero => exact (remap_props (p := x + delta α x 0) hx).1
  | succ n ih =>
    have hh := off_axis ih α (n+1)
    exact (remap_props (p := orbit α x (n+1) + delta α (orbit α x (n+1)) (n+1))
      (by linarith only [hh])).1

private theorem perturbed (p e : Point) : ‖mer (p+e) - mer p‖ ≤ length e := by
  have he := abs_norm_sub_norm_le (p.1+e.1) p.1
  rw [add_sub_cancel_left] at he
  have h := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at h
  apply le_of_sq_le_sq _ (show 0 ≤ length e from norm_nonneg _)
  rw [sq,length_sq,Complex.sub_im,Complex.sub_re]
  change (p.2+e.2-p.2)^2 + (‖p.1+e.1‖-‖p.1‖)^2 ≤ _
  rw [add_sub_cancel_left]
  linarith only [h]

theorem radial_step {p : Point} (hp : On p) (α : ℝ) (n : ℕ) :
    radialError (advance α n p) ≤ (4/5)*radialError p + envelope α n := by
  let q := p + delta α p n
  have hl : 2/5 ≤ ‖q.1‖ := off_axis hp α n
  have hr := remap_props (p := q) (by linarith)
  change ‖mer (remap q) - target‖ ≤ _
  rw [hr.2.1]
  apply (contraction (w := mer q) (hl.trans (radial_le q))).trans
  have h : ‖mer q - mer p‖ ≤ envelope α n := (perturbed _ _).trans (delta_fades α hp n)
  unfold radialError
  have ht := dist_triangle (mer q) (mer p) target
  simp only [dist_eq_norm] at ht
  linarith only [ht,h,norm_nonneg (mer q-mer p)]

theorem angular_step {p : Point} (hp : On p) (α : ℝ) (n : ℕ) :
    dist (dir p.1) (dir (advance α n p).1) ≤ 3 * envelope α n := by
  let q := p + delta α p n
  have hl : 2/5 ≤ ‖q.1‖ := off_axis hp α n
  have hq : 0 < ‖q.1‖ := by linarith
  have hr := (remap_props hq).2.2
  change dist (dir p.1) (dir (remap q).1) ≤ _
  rw [hr,dist_eq_norm]
  have hx : 0 < ‖p.1‖ := by linarith [hp.1]
  have he : ‖p.1-q.1‖ ≤ envelope α n := by
    change ‖p.1 - (p.1 + (delta α p n).1)‖ ≤ _
    rw [sub_add_cancel_left,norm_neg]
    exact (radial_le _).trans (delta_fades α hp n)
  have hf := pow_le_pow_left₀ (norm_nonneg _) he 2
  have hg : 1/5 ≤ ‖p.1‖*‖q.1‖ := by nlinarith [hp.1]
  have hh := mul_le_mul_of_nonneg_right hg (sq_nonneg ‖dir p.1-dir q.1‖)
  apply le_of_sq_le_sq _ (by linarith [norm_nonneg (p.1-q.1)])
  linarith only [hf,hh,dir_distance hx hq,sq_nonneg (envelope α n)]

private theorem stable {r d : ℕ → ℝ} (hr : ∀ i, 0 ≤ r i)
    (hs : ∀ i, r (i+1) ≤ (4/5)*r i + d i) (hd : Summable d) (hp : ∀ i, 0 ≤ d i) :
    Summable r := by
  apply summable_of_sum_range_le (c := 5*(r 0 + ∑' i, d i)) hr
  intro n
  have he : ∑ i ∈ Finset.range n, (r (i+1)-r i) ≤
      ∑ i ∈ Finset.range n, (d i - (1/5)*r i) :=
    Finset.sum_le_sum fun i _ => by linarith only [hs i]
  rw [Finset.sum_range_sub,Finset.sum_sub_distrib,← Finset.mul_sum] at he
  have hu := hd.sum_le_tsum (Finset.range n) (fun i _ => hp i)
  linarith only [he,hu,hr n]

theorem endpoint {α : ℝ} {x : Point} (hx : Admissible α x) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ Tendsto (orbit α x) atTop (𝓝 (make target u)) := by
  let s (n : ℕ) := orbit α x (n+1)
  have hs (n : ℕ) : On (s n) := on_orbit hx n
  have hd : Summable (fun n : ℕ => envelope α (n+1)) :=
    (summable_nat_add_iff 1).mpr (summable_envelope α)
  have hm : Summable (fun n => radialError (s n)) :=
    stable (fun _ => norm_nonneg _) (fun n => radial_step (hs n) α (n+1)) hd
      (fun n => by unfold envelope; positivity)
  have ht : Tendsto (fun n => mer (s n)) atTop (𝓝 target) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr hm.tendsto_atTop_zero
  have hc : CauchySeq (fun n => dir (s n).1) := cauchySeq_of_dist_le_of_summable _
    (fun n => angular_step (hs n) α (n+1)) (hd.mul_left 3)
  obtain ⟨u,hu⟩ := cauchySeq_tendsto_of_complete hc
  have hp (n : ℕ) : 0 < ‖(s n).1‖ := by linarith [(hs n).1]
  refine ⟨u,?_,?_⟩
  · have he : (fun n => ‖dir (s n).1‖) = fun _ : ℕ => (1:ℝ) := funext fun n => unit (hp n)
    exact tendsto_nhds_unique hu.norm (by rw [he]; exact tendsto_const_nhds)
  · have hi := (Complex.continuous_im.tendsto target).comp ht
    have hr := (Complex.continuous_re.tendsto target).comp ht
    have hm' : Tendsto (fun n => make (mer (s n)) (dir (s n).1)) atTop
        (𝓝 (make target u)) := (hi.smul hu).prodMk_nhds hr
    have he : (fun n => make (mer (s n)) (dir (s n).1)) = s :=
      funext fun n => Prod.ext (rebuild (hp n)) rfl
    rw [he] at hm'
    exact (tendsto_add_atTop_iff_nat 1).mp hm'

theorem radius_pos : 0 < target.im := by change 0 < radius; unfold radius; positivity

theorem zero_drive_fixed {u : ℂ} (hu : ‖u‖ = 1) (n : ℕ) :
    Admissible 0 (make target u) ∧ orbit 0 (make target u) n = make target u := by
  have hd (k : ℕ) : delta 0 (make target u) k = 0 := by simp [delta,kick]
  constructor
  · rw [Admissible,hd,add_zero]
    change 0 < ‖target.im • u‖
    rw [norm_smul,hu,Real.norm_eq_abs,abs_of_pos radius_pos,mul_one]
    exact radius_pos
  · induction n with
    | zero => rfl
    | succ n ih =>
      rw [orbit,ih,advance,hd,add_zero,remap,mer_make radius_pos.le hu,limit_circle.2]
      exact congrArg (make target) (scaled_dir radius_pos hu)

theorem distinct_endpoints {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hne : u ≠ v) :
    make target u ≠ make target v := by
  intro he
  have hh : dir (target.im • u) = dir (target.im • v) := congrArg (fun p : Point => dir p.1) he
  rw [scaled_dir radius_pos hu,scaled_dir radius_pos hv] at hh
  exact hne hh

end TriOctagon.Fading
