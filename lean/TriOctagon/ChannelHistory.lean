module

public import TriOctagon.ChannelShift
public import TriOctagon.DrivenDynamics

/-! Build the causal queue using the spatially varying translation.
The only chart needed is the time/space identification on the first slab. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Driven.Channel
open MeasureTheory Filter Set PeriodicExchange
open scoped RealInnerProductSpace

variable {X A B : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
  [NormedAddCommGroup A] [InnerProductSpace ℝ A]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B]
variable {θ : X → ℝ} {h : ℝ}

/-- An isometric identification of the time-slab signal space with the
joint label/time functions supported in 0 < t ≤ h. -/
structure First (μ : Measure X) (A B : Type*) [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] (h : ℝ) where
  put : B →ₗᵢ[ℝ] Future μ A
  onto : ∀ x : Future μ A, due (fun _ => h) x.val ↔ ∃ b, put b = x

variable (f : First μ A B h) (hh : 0 < h)

def wait (hh : 0 < h) : Future μ A →ₗᵢ[ℝ] Future μ A :=
  push (measurable_const : Measurable (fun _ : X => h)) (fun _ => hh.le)

def joinSlab (f : First μ A B h) (hh : 0 < h) :
    Pair B (Future μ A) →ₗᵢ[ℝ] Future μ A where
  toFun p := f.put p.fst + wait hh p.snd
  map_add' p q := by
    rw [WithLp.add_fst,WithLp.add_snd,map_add,map_add]
    abel
  map_smul' c p := by
    rw [WithLp.smul_fst,WithLp.smul_snd,map_smul,map_smul]
    exact (smul_add c _ _).symm
  norm_map' p := by
    have he : ⟪f.put p.fst,wait hh p.snd⟫ = 0 :=
      separate ((f.onto _).mpr ⟨_,rfl⟩) (delayed measurable_const p.snd)
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖f.put p.fst + wait hh p.snd‖^2 = _
    rw [norm_add_sq_real,he,LinearIsometry.norm_map,LinearIsometry.norm_map,
      WithLp.prod_norm_sq_eq_of_L2,mul_zero,add_zero]

theorem join_onto : Function.Surjective (joinSlab f hh) := by
  intro u
  obtain ⟨x,y,hxy,hx,hy⟩ := partition (fun _ => h) measurable_const u
  obtain ⟨b,rfl⟩ := (f.onto _).mp hx
  obtain ⟨v,rfl⟩ := pull measurable_const (fun _ => hh.le) y hy
  exact ⟨WithLp.toLp 2 (b,v),hxy⟩

def charts (f : First μ A B h) (hh : 0 < h) :=
  LinearIsometryEquiv.ofSurjective (joinSlab f hh) (join_onto f hh)

theorem charts_shift (x : Future μ A) :
    charts f hh (WithLp.toLp 2 (0,x)) = wait hh x := by
  change f.put 0 + wait hh x = _
  rw [map_zero,zero_add]

variable (ht : Measurable θ) (hd : ∀ x, h ≤ θ x)

def geometry (f : First μ A B h) (hh : 0 < h) (ht : Measurable θ) (hd : ∀ x, h ≤ θ x) :
    Delay (Future μ A) B where
  split := (charts f hh).symm
  lag := push ht (fun x => hh.le.trans (hd x))
  causal u := by
    have hq : quiet (fun _ => h) (push ht (fun x => hh.le.trans (hd x)) u).val := by
      filter_upwards [delayed ht u] with z hz hz'
      exact hz (hz'.trans (hd z.1))
    obtain ⟨v,hv⟩ := pull measurable_const (fun _ => hh.le) _ hq
    rw [← hv]
    change ((charts f hh).symm (wait hh v)).fst = _
    rw [← charts_shift f hh,(charts f hh).symm_apply_apply];rfl
  stationary x := by
    rw [LinearIsometryEquiv.symm_symm,charts_shift,charts_shift]
    apply Subtype.ext
    change translate ht (translate (measurable_const (a:=h)) x.val) =
      translate (measurable_const (a:=h)) (translate ht x.val)
    rw [translate_comp,translate_comp]
    apply Lp.ext
    filter_upwards [translated (ht.add (measurable_const (a:=h))) x.val,
      translated ((measurable_const (a:=h)).add ht) x.val] with z hz hz'
    rw [hz,hz',Pi.add_apply,Pi.add_apply,add_comm (θ z.1)]

theorem startup (u : Future μ A) :
    (geometry f hh ht hd).Valid u ↔ due θ u.val :=
  allowed_iff ht (fun x => hh.le.trans (hd x)) u

/-- Whole outflow up to a slab horizon, followed by the pending remainder,
equals startup plus the time-shifted inflow at the actual local delay. -/
theorem arrival (a : ℕ → B) (u : ℕ → Future μ A)
    (hs : ∀ n, u (n+1) = (geometry f hh ht hd).advance (u n) (a n)) (n : ℕ) :
    let d := geometry f hh ht hd
    ∀ᵐ z ∂μ.prod volume,
      (d.history (fun k => d.head (u k)) n + d.shift^[n] (u n)).val z =
        (u 0).val z + (d.history a n).val (z.1,z.2-θ z.1) := by
  intro d
  rw [d.history_eq a u hs]
  change ∀ᵐ z ∂μ.prod volume, ((u 0).val + translate ht (d.history a n).val) z = _
  filter_upwards [translated ht (d.history a n).val,
    Lp.coeFn_add (u 0).val (translate ht (d.history a n).val)] with z hz hsum
  rw [hsum,Pi.add_apply,hz]

end TriOctagon.Driven.Channel
