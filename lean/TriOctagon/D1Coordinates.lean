module

public import TriOctagon.AlignedBranch

/-! The positive D1 coordinates in (D31)–(D33). The channel phases are
the actual cube roots of unity. Multiplying by them commutes with each
regular prestage kick, while the graph term acquires signed coefficients. -/
@[expose] public section
noncomputable section
namespace TriOctagon.D1
open Native ResponseDrift
open scoped Real ComplexConjugate

def ζ : ℂ := ⟨-1/2,√3/2⟩
def q (i : Site) : ℂ := if i = 0 then 1 else if i = 1 then ζ else conj ζ
def radius : ℝ := √2/2
def ref (i : Site) : ℂ := radius*q i
def embed (w : Tri) : Tri := fun i => ref i * w i

theorem root_id : ζ^2 = conj ζ ∧ ζ*conj ζ = 1 ∧ ζ+conj ζ = -1 := by
  simp only [pow_two]
  constructor
  · apply Complex.ext <;> simp [ζ] <;> ring_nf
    simp [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
    norm_num
  constructor
  · apply Complex.ext <;> simp [ζ] <;> ring_nf
    simp [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
    norm_num
  · apply Complex.ext <;> norm_num [ζ]

theorem q_next (i : Site) : q (i+1) = q i * ζ := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
  rcases hi with rfl|rfl|rfl
  · simp [q]
  · simp [q,show (1:Site)+1 = 2 by decide,show (2:Site) ≠ 1 by decide,
      show (2:Site) ≠ 0 by decide,← pow_two,root_id.1]
  · simp [q,show (2:Site)+1 = 0 by decide,show (2:Site) ≠ 1 by decide,
      show (2:Site) ≠ 0 by decide,mul_comm (conj ζ) ζ,root_id.2.1]

theorem q_prev (i : Site) : q (i-1) = q i * conj ζ := by
  calc
    _ = q (i-1) * (ζ * conj ζ) := by rw [root_id.2.1,mul_one]
    _ = _ := by rw [← mul_assoc,← q_next,sub_add_cancel]

theorem q_cube (i : Site) : q i^3 = 1 := by
  have hz : ζ^3 = 1 := by rw [show 3 = 1+2 from rfl,pow_add,pow_one,root_id.1,root_id.2.1]
  unfold q
  split
  · simp
  split
  · exact hz
  · rw [← map_pow,hz,map_one]

theorem q_unit (i : Site) : ‖q i‖ = 1 := by
  have h := congrArg norm (q_cube i)
  rw [norm_pow,norm_one] at h
  exact (show Odd 3 by decide).strictMono_pow.injective (by simpa using h)

theorem radius_pos : 0 < radius := by unfold radius; positivity
theorem ref_norm (i : Site) : ‖ref i‖^2 = 1/2 := by
  rw [ref,norm_mul,Complex.norm_real,Real.norm_of_nonneg radius_pos.le,q_unit,mul_one,
    radius,div_pow,Real.sq_sqrt (by norm_num)]
  norm_num

theorem ref_ne (i : Site) : ref i ≠ 0 := by
  intro he
  have hh := ref_norm i
  norm_num [he] at hh

theorem ref_angle (i : Site) : (3:ℕ) • ((ref i).arg : Real.Angle) = 0 := by
  rw [← Complex.arg_pow_coe_angle,ref,mul_pow,q_cube,mul_one,← Complex.ofReal_pow,
    Complex.arg_ofReal_of_nonneg (pow_nonneg radius_pos.le _)]
  rfl

theorem pair_embed {w : Tri} {i j : Site} (hi : w i ≠ 0) (hj : w j ≠ 0) :
    pair (embed w i) (embed w j) = pair (w i) (w j) := by
  rw [Symmetry.pair_angle,Symmetry.pair_angle,embed,embed,
    Complex.arg_mul_coe_angle (ref_ne _) hj,Complex.arg_mul_coe_angle (ref_ne _) hi,
    smul_sub,smul_add,smul_add,ref_angle,ref_angle,zero_add,zero_add,smul_sub]

def amp (x : Vec) (w : Tri) (i : Site) :=
  w i * ((1 + x i - Complex.normSq (w i)/2 : ℝ) : ℂ) +
    (ζ*w (i+1) + conj ζ*w (i-1) - 2*w i)/6

def stage (h : ℝ) (x : Vec) (w : Tri) : Tri := fun i => w i + h * amp x w i

theorem prestage (h : ℝ) (x : Vec) (w : Tri) :
    pre h (h/6) (1+x) (embed w) = embed (stage h x w) := by
  funext i
  simp only [pre,lap,Pi.add_apply,Pi.one_apply,embed,stage,amp,← Complex.ofReal_pow]
  rw [norm_mul,mul_pow,ref_norm,Complex.sq_norm]
  simp only [ref,q_next,q_prev]
  push_cast
  ring

@[simp] theorem amp_ref (i : Site) : amp 0 1 i = 0 := by
  simp [amp,root_id.2.2]
  norm_num

@[simp] theorem stage_ref (h : ℝ) : stage h 0 1 = 1 := by funext i; simp [stage]

def sine (a b : ℂ) : ℝ := (a.re * b.im - b.re * a.im) / (‖a‖ * ‖b‖)
def triple (a b : ℂ) : ℝ := 3*sine a b - 4*(sine a b)^3
def dose (p : Tri) : Vec := fun i => (triple (p i) (p (i-1)) + triple (p i) (p (i+1)))/30

theorem triple_pair {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) : pair a b = triple a b := by
  have hs : Real.sin (b.arg - a.arg) = sine a b := by
    rw [Real.sin_sub,Complex.sin_arg,Complex.sin_arg,Complex.cos_arg ha,Complex.cos_arg hb,sine]
    have hu := norm_ne_zero_iff.mpr ha
    have hv := norm_ne_zero_iff.mpr hb
    field_simp
  rw [Native.pair,Real.sin_three_mul,hs,triple]

@[simp] theorem dose_ref : dose 1 = 0 := by funext i; simp [dose,triple,sine]

theorem kick_embed (h : ℝ) {p : Tri} (hp : ∀ i, p i ≠ 0) (i : Site) :
    kick (h/30) (embed p) i = h * dose p i := by
  simp only [kick,pair_embed (hp _) (hp _),triple_pair (hp _) (hp _),dose]
  ring

end TriOctagon.D1
