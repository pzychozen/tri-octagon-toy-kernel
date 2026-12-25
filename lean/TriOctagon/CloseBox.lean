module

public import TriOctagon.Turning

/-! A second enclosure of the same native map, expanding each real cubic
about the lower endpoint to avoid repeated interval dependence. -/
@[expose] public section
namespace TriOctagon.CloseBox
open Native Bearings Enclose Boxes Turning

def anchor (x : Box) : Box := ⟨x.lo,x.lo⟩
def factor (k c : Box) := minus (plus (int 1) (over (minus k c) 10)) (over (int 1) 30)
def cubic (k x y : Box) :=
  let a := anchor x
  let base := plus (sq a) (sq y)
  plus (times a (factor k base))
    (times (minus x a) (factor k (plus base (plus (sq x) (times x a)))))
def tight (x : Row) : Row := fun i =>
  let a := x i
  sum (cubic (well i) a.1 a.2,cubic (well i) a.2 a.1)
    (scale (over (int 1) 60) (sum (x (i-1)) (x (i+1))))
def stepBox (x : Row) : Row := fun i => rotated (tight x i) (kickBox (tight x) i)
def allowed (x : Row) := decide (0 < (size (tight x 0)).lo ∧ 0 < (size (tight x 1)).lo ∧ 0 < (size (tight x 2)).lo)

variable {k x y : Box} {u v w : ℝ}

theorem anchored (x : Box) : In (anchor x) (x.lo/S) := by
  unfold In anchor
  simp [div_mul_cancel₀ _ Boxes.positive.ne']

theorem coeff (hk : In k w) (hx : In x u) : In (factor k x) (1+(w-u)/10-1/30) := by
  simpa [factor] using ((exactInt 1).add ((hk.sub hx).div (show (0:ℤ) < 10 by decide))).sub
    ((exactInt 1).div (show (0:ℤ) < 30 by decide))

theorem centered (hk : In k w) (hx : In x u) (hy : In y v) :
    In (cubic k x y) (u*(1+(w-(u^2+v^2))/10-1/30)) := by
  have ha := anchored x
  have hb := ha.pow2.add hy.pow2
  have h := (ha.mul (coeff hk hb)).add
    ((hx.sub ha).mul (coeff hk (hb.add (hx.pow2.add (hx.mul ha)))))
  convert h using 1
  · rfl
  · ring

variable {a : Cell} {z : ℂ}
theorem onsite (hk : In k w) (ha : Holds a z) :
    Holds (cubic k a.1 a.2,cubic k a.2 a.1) (z*((1+(w-‖z‖^2)/10-1/30 : ℝ):ℂ)) := by
  simp only [Holds,Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,zero_add,← pow_two]
  constructor
  · exact centered hk ha.1 ha.2
  · rw [add_comm (z.re^2)]; exact centered hk ha.2 ha.1

variable {row : Row} {q : State 3}
theorem pre_bound (hx : Covers row q) :
    Covers (tight row) (pre (1/10) (1/60) phaseWells q) := by
  intro i
  have hg := ((hx (i-1)).add (hx (i+1))).scaled ((exactInt 1).div (show (0:ℤ) < 60 by decide))
  unfold pre lap
  convert (onsite (wells i) (hx i)).add hg using 1
  · rfl
  · push_cast
    ring

theorem usable (h : allowed row) (i : ZMod 3) : 0 < (size (tight row i)).lo := by
  have hv := of_decide_eq_true h
  rcases three i with rfl|rfl|rfl
  · exact hv.1
  · exact hv.2.1
  · exact hv.2.2

theorem step (hx : Covers row q) (ho : allowed row) : Covers (stepBox row) (phaseStep q) := by
  intro i
  have hv := pre_bound hx
  apply (hv i).rotate _ (small _ i)
  have h (j : ZMod 3) := (hv i).pair (hv j) (usable ho i) (usable ho j)
  simp only [kick,kickBox]
  simpa only [Int.cast_ofNat,div_eq_mul_inv,one_mul,mul_comm] using
    ((h (i-1)).add (h (i+1))).div (show (0:ℤ) < 300 by decide)

def around (n : ℤ) : Box := ⟨n*S-10^21,n*S+10^21⟩
def start : Row := fun i => (around 1,if i = 2 then around (-2) else around 1)
def course : ℕ → V
  | 0 => pack start
  | n+1 => pack (stepBox (unpack (course n)))

def near (q : State 3) := ∀ i, |(q i).re - (initial i).re| ≤ 1/10^9 ∧
    |(q i).im - (initial i).im| ≤ 1/10^9

theorem origin : near initial := by simp [near]

theorem around_bound {n : ℤ} (h : |u-n| ≤ 1/10^9) : In (around n) u := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  simp only [In,around,S]
  push_cast
  constructor <;> linarith

theorem base (hx : near q) : Covers start q := by
  intro i
  obtain ⟨hr,hi⟩ := hx i
  simp only [initial] at hr hi
  refine ⟨around_bound (n := 1) (by simpa using hr),?_⟩
  simp only [start]
  by_cases he : i = 2 <;> simp only [he,ite_true,ite_false] at hi ⊢
  · exact around_bound (n := -2) (by simpa using hi)
  · exact around_bound (n := 1) (by simpa using hi)

end TriOctagon.CloseBox
