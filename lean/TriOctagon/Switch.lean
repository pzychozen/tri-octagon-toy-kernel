module

public import TriOctagon.Stores
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# GM03 matched controls and identification

Each test uses one reached state and the ordinary update at that same state.
The displacement projector is for registered real coordinates.
-/

@[expose] public section
noncomputable section
namespace TriOctagon.Switch
open Stores

/-- An off step preserves any incoming multiplier, even for a different next direction. -/
theorem persistent {S h s L : ℝ} (off : residual 0 S h s L = 0) :
    s = h ∧ nextStore h s = h := by
  have h₁ := (nonneutral S h s L).mp off
  exact ⟨h₁, by rw [nextStore, h₁]; ring⟩

theorem sustained {S : ℝ} {s h L : ℕ → ℝ}
    (off : ∀ n, residual 0 S (h n) (s n) (L n) = 0)
    (step : ∀ n, h (n+1) = nextStore (h n) (s n)) (n : ℕ) :
    h n = h 0 ∧ s n = h 0 := by
  have he : h n = h 0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [step, (persistent (off n)).2, ih]
  exact ⟨he, (persistent (off n)).1.trans he⟩

theorem doubling {S s t L : ℝ} (off : residual 0 S (nextStore 1 s) t L = 0) :
    t = 2*s-1 ∧ t-1 = 2*(s-1) := by
  have he := (persistent off).1
  unfold nextStore at he
  exact ⟨he, by rw [he]; ring⟩

section Matched
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Matches (q exposed control : E) (s : ℝ) := exposed - q = (2*s-1) • (control - q)

theorem matched (q Fq : E) {S T s t u L M : ℝ} (off : residual 0 S (nextStore 1 s) t L = 0)
    (fresh : residual 0 T 1 u M = 0) :
    advance q Fq u = Fq ∧ Matches q (advance q Fq t) (advance q Fq u) s := by
  rw [(persistent fresh).1, (doubling off).1]
  simp [advance, Matches]

/-- Failure excludes every fit of the scales and both line-work terms. -/
theorem rejects {q Fq exposed control : E} {s : ℝ} (bad : ¬ Matches q exposed control s) :
    ¬ ∃ S T t u L M, residual 0 S (nextStore 1 s) t L = 0 ∧ residual 0 T 1 u M = 0 ∧
      exposed = advance q Fq t ∧ control = advance q Fq u := by
  rintro ⟨S,T,t,u,L,M,off,fresh,rfl,rfl⟩
  exact bad (matched q Fq off fresh).2

theorem distinguish {q exposed control : E} {s : ℝ} (match_eq : Matches q exposed control s)
    (hn : control ≠ q) (hs : s ≠ 1) : exposed ≠ control := by
  intro h
  subst exposed
  have hz : (2*s-1-1) • (control - q) = 0 := by
    rw [sub_smul, one_smul, ← match_eq, sub_self]
  exact hs (by linarith [(smul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hn)])

end Matched

theorem switch_work (a b S T U h k : ℝ) :
    total b S T U h k - total a S T U h k = (b-a)*U := by
  unfold total
  ring

theorem geometry_work (η S T h k G C r₀ r₁ : ℝ) (a b : Source) (n₀ n₁ : V) :
    total η S T (energy G C r₁ n₁ a b) h k - total η S T (energy G C r₀ n₀ a b) h k =
      -η*G*a.1*b.1*(1/r₁-1/r₀) + η*C*(
        (dot a.2 b.2 - 3*dot n₁ a.2*dot n₁ b.2)/r₁^3 -
        (dot a.2 b.2 - 3*dot n₀ a.2*dot n₀ b.2)/r₀^3) := by
  unfold total energy Work.gravity
  ring

theorem simultaneous_work {a U : ℝ → ℝ} {t a' U' : ℝ}
    (ha : HasDerivAt a a' t) (hU : HasDerivAt U U' t) :
    HasDerivAt (fun u => a u * U u) (U t * a' + a t * U') t := by
  rw [mul_comm (U t) a']
  exact ha.mul hU

section Registered
open scoped RealInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def gain (x d : E) := ⟪x, d⟫ / ⟪d, d⟫
def perp (x d : E) := x - gain x d • d

theorem perpendicular (x : E) {d : E} (hd : d ≠ 0) : ⟪perp x d, d⟫ = 0 := by
  have hp : 0 < ⟪d,d⟫ := by rw [real_inner_self_eq_norm_sq]; positivity
  rw [perp,inner_sub_left,real_inner_smul_left,gain,div_mul_cancel₀ _ hp.ne',sub_self]

theorem recovered (s : ℝ) {d : E} (hd : d ≠ 0) : gain (s • d) d = s := by
  have hp : 0 < ⟪d,d⟫ := by rw [real_inner_self_eq_norm_sq]; positivity
  rw [gain, real_inner_smul_left, mul_div_cancel_right₀ _ hp.ne']

theorem residual_iff (x : E) {d : E} (hd : d ≠ 0) :
    perp x d = 0 ↔ ∃ s : ℝ, x = s • d := by
  constructor
  · intro h
    exact ⟨_, sub_eq_zero.mp h⟩
  · rintro ⟨s,rfl⟩
    rw [perp, recovered s hd, sub_self]

theorem error_bound (x e : E) {d : E} (hd : d ≠ 0) :
    |gain (x+e) d - gain x d| ≤ ‖e‖ / ‖d‖ := by
  have hp : 0 < ‖d‖ := norm_pos_iff.mpr hd
  rw [gain, gain, inner_add_left, add_div, add_sub_cancel_left, abs_div,
    real_inner_self_eq_norm_sq, abs_of_pos (by positivity : 0 < ‖d‖^2)]
  apply (div_le_div_of_nonneg_right (abs_real_inner_le_norm e d) (sq_nonneg ‖d‖)).trans
  exact le_of_eq (by field_simp)

end Registered

/-- Symmetric neutral preparation, with loaded endpoint energy U₁. -/
theorem scale_balance (η S U₀ U₁ s : ℝ) :
    total η S S U₁ (nextStore 1 s) (nextStore 1 s) - total η S S U₀ 1 1 =
      η*(U₁-U₀) + 4*S*s*(s-1) := by
  unfold total store nextStore
  ring

def estimate (u s : ℝ) := -u/(4*s*(s-1))

theorem scale_iff {S η u s : ℝ} (he : η ≠ 0) (hs : s ≠ 0) (ho : s ≠ 1) :
    η*u + 4*S*s*(s-1) = 0 ↔ S/η = estimate u s := by
  have h := sub_ne_zero.mpr ho
  rw [estimate]
  field_simp
  constructor <;> intro h₁ <;> linarith

theorem neutral_independent {η u : ℝ} (he : η ≠ 0) (S : ℝ) :
    η*u + 4*S*1*(1-1) = 0 ↔ u = 0 := by simp [he]

theorem sensitivity {u s : ℝ → ℝ} {t du ds : ℝ}
    (hu : HasDerivAt u du t) (hs : HasDerivAt s ds t)
    (hu0 : u t ≠ 0) (hs0 : s t ≠ 0) (hs1 : s t ≠ 1) :
    HasDerivAt (fun x => estimate (u x) (s x))
      (estimate (u t) (s t) * (du/u t - (2*s t-1)/(s t*(s t-1))*ds)) t := by
  have hh := sub_ne_zero.mpr hs1
  have h := hu.neg.div ((hs.const_mul 4).mul (hs.sub_const 1)) (by
    change 4*s t*(s t-1) ≠ 0
    exact mul_ne_zero (mul_ne_zero (by norm_num) hs0) hh)
  unfold estimate
  convert h using 1
  dsimp
  field_simp
  ring

theorem ratio_row {G C α κ S η j k s : ℝ} (hS : 0 < S) (he : η ≠ 0)
    (bal : η*(G*α^2*j + C*κ^2*k) + 4*S*s*(s-1) = 0) :
    G*α^2/S*j + C*κ^2/S*k = -(4*s*(s-1))/η := by
  field_simp
  linarith

theorem recover_ratios {a b c d u v x y : ℝ} (hd : a*d-b*c ≠ 0)
    (h₁ : x*a+y*b = u) (h₂ : x*c+y*d = v) :
    x = (u*d-v*b)/(a*d-b*c) ∧ y = (a*v-c*u)/(a*d-b*c) := by
  rw [← h₁, ← h₂, eq_div_iff hd, eq_div_iff hd]
  constructor <;> ring

theorem signed_rank {a b c d : ℝ} (ha : 0 < a) (hb : b < 0) (hc : 0 < c) (hd : 0 < d) :
    0 < a*d-b*c := sub_pos.mpr ((mul_neg_of_neg_of_pos hb hc).trans (mul_pos ha hd))

theorem common_scale (G C α κ S : ℝ) {c : ℝ} (hc : 0 < c) (hS : 0 < S) :
    G*(c*α)^2/(c^2*S) = G*α^2/S ∧ C*(c*κ)^2/(c^2*S) = C*κ^2/S ∧
    C*(-κ)^2/S = C*κ^2/S := by
  refine ⟨?_,?_,by rw [neg_sq]⟩ <;> field_simp

end TriOctagon.Switch
