module

public import TriOctagon.AngularDecay

/-! Paper F §12.1. Telescoping the coefficient and its first variation.
The variation equations are the input from the phase step in (54). -/
@[expose] public section
noncomputable section
namespace TriOctagon.Angular
open Filter Topology

def accumulated (a ε : ℝ) (n : ℕ) := R a ε (z₀-z a ε n)
def correction (a ε : ℝ) (v : Z) (n : ℕ) :=
  R a ε (Ps (T a ε (accumulated a ε n)) - v)

theorem R_sub (a ε : ℝ) (v w : Z) : R a ε v - R a ε w = R a ε (v-w) := by
  ext <;> simp only [R,Prod.fst_sub,Prod.snd_sub] <;> ring
theorem T_sub (a ε : ℝ) (v w : Z) : T a ε v - T a ε w = T a ε (v-w) := by
  ext <;> simp only [T,Prod.fst_sub,Prod.snd_sub] <;> ring
theorem L_sub (a ε : ℝ) (v w : Z) : L a ε v - L a ε w = L a ε (v-w) := by
  simp only [L,Prod.fst_sub,Prod.snd_sub]; ring
theorem Ps_sub (v w : Z) : Ps v - Ps w = Ps (v-w) := by
  ext <;> simp only [Ps,Prod.fst_sub,Prod.snd_sub] <;> ring
theorem Ls_sub (v w : Z) : Ls v - Ls w = Ls (v-w) := by
  simp only [Ls,Prod.fst_sub,Prod.snd_sub]; ring

variable {a ε : ℝ}

theorem accumulated_step (h : Range a ε) (n : ℕ) :
    accumulated a ε (n+1) - accumulated a ε n = z a ε n := by
  rw [accumulated,accumulated,R_sub,sub_sub_sub_cancel_left,system,left_inverse h]

theorem coefficient_sum (h : Range a ε) (n : ℕ) :
    κ a ε n = L a ε (accumulated a ε n) := by
  induction n with
  | zero => simp [accumulated,z_initial,L,R,κ,K,jet,lift,init]
  | succ n ih =>
    have he := increment (h.r0.trans h.ra).ne' ε n
    rw [ih,← accumulated_step h n,← L_sub] at he
    linarith

theorem accumulated_limit (h : Range a ε) :
    Tendsto (accumulated a ε) atTop (𝓝 (R a ε z₀)) := by
  have hc : Continuous (R a ε) := by unfold R; fun_prop
  unfold accumulated
  simpa only [Function.comp_def,sub_zero] using
    (hc.tendsto (z₀-0)).comp (tendsto_const_nhds.sub (z_decay h))

theorem coefficient_limit (h : Range a ε) : Tendsto (κ a ε) atTop (𝓝 (constantTerm a ε)) := by
  have hc : Continuous (L a ε) := by unfold L; fun_prop
  exact ((hc.tendsto _).comp (accumulated_limit h)).congr' (Eventually.of_forall fun n =>
    (coefficient_sum h n).symm)

structure Variation (a ε : ℝ) (v : ℕ → Z) (b : ℕ → ℝ) : Prop where
  initial : v 0 = 0
  initial_angle : b 0 = 0
  state : ∀ n, v (n+1) = T a ε (v n) + Ps (T a ε (z a ε n))
  angle : ∀ n, b (n+1) - b n = L a ε (v n) + Ls (T a ε (z a ε n))

variable {v : ℕ → Z} {b : ℕ → ℝ}

theorem correction_step (h : Range a ε) (hv : Variation a ε v b) (n : ℕ) :
    correction a ε (v (n+1)) (n+1) - correction a ε (v n) n = v n := by
  rw [correction,correction,R_sub,sub_sub_sub_comm,Ps_sub,T_sub,accumulated_step h,hv.state]
  convert left_inverse h (v n) using 2
  abel

theorem variation_sum (h : Range a ε) (hv : Variation a ε v b) (n : ℕ) :
    b n = L a ε (correction a ε (v n) n) + Ls (T a ε (accumulated a ε n)) := by
  induction n with
  | zero =>
    simp [hv.initial,hv.initial_angle,correction,accumulated,z_initial,T,Ps,L,Ls,R]
  | succ n ih =>
    have he := hv.angle n
    rw [← correction_step h hv n,← accumulated_step h n,← T_sub,← Ls_sub,← L_sub,ih] at he
    linarith

theorem variation_limit (h : Range a ε) (hv : Variation a ε v b) :
    Tendsto b atTop (𝓝 (slope a ε)) := by
  have hc : Continuous (fun z : Z × Z =>
      L a ε (R a ε (Ps (T a ε z.1) - z.2)) + Ls (T a ε z.1)) := by
    unfold L R Ps Ls T
    fun_prop
  have ht := (hc.tendsto _).comp ((accumulated_limit h).prodMk_nhds (variation_decay h hv.state))
  simp only [Function.comp_def,sub_zero] at ht
  rw [slope,add_comm (Ls _)]
  exact ht.congr' (Eventually.of_forall fun n => (variation_sum h hv n).symm)

end TriOctagon.Angular
