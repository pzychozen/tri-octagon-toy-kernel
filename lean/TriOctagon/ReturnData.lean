module

public import TriOctagon.ReturnBox

/-! Exact fractions in CA04/CERTIFICATE.json. The source interval propagation
for the block and the derivative remains an explicit hypothesis. -/
@[expose] public section
namespace TriOctagon.ReturnData
open ReturnBox Set Filter Topology
open scoped NNReal
noncomputable section

set_option maxHeartbeats 1500000
def centre : Plane := (3296863744182679/9007199254740992,4382175857337591/36028797018963968)
def residual : Plane := (2119837815850317870010619921133/730750818665451459101842416358141509827966271488,
    28905584044005146340323721509469/182687704666362864775460604089535377456991567872)

def small : Plane := (1/1000000,1/100000)
def smallA : Plane := (120704489651729650106159325148929/365375409332725729550921208179070754913983135744,
    53484944913768941888849688904977889/365375409332725729550921208179070754913983135744)
def smallB : Plane := (2804585292884625783429533385650443579623272449/1461501637330902918203684832716283019655932542976,
    77680138270748971139858632809067909095016964021/91343852333181432387730302044767688728495783936)
def smallQ : ℝ≥0 := 853 / 1000

theorem small_test : Checks small residual smallA smallB smallQ := by
  constructor <;> norm_num [small,smallA,smallB,smallQ,residual]

theorem small_weighted :
    smallA.1*small.1 + smallA.2*small.2 < 0.851*small.1 ∧
    smallB.1*small.1 + smallB.2*small.2 < 0.851*small.2 := by
  norm_num [small,smallA,smallB]

def large : Plane := (1/1000,1/10)
def largeA : Plane := (1965874250564766248646455229279059/730750818665451459101842416358141509827966271488,
    310108206938493084888028281517804703/730750818665451459101842416358141509827966271488)
def largeB : Plane := (125358713803233738950185988198409869289630991/22835963083295358096932575511191922182123945984,
    675596603662193976414859505350610109711949560141/730750818665451459101842416358141509827966271488)
def largeQ : ℝ≥0 := 931 / 1000

theorem large_test : Checks large residual largeA largeB largeQ := by
  constructor <;> norm_num [large,largeA,largeB,largeQ,residual]

theorem large_weighted :
    largeA.1*large.1 + largeA.2*large.2 < 0.925*large.1 ∧
    largeB.1*large.1 + largeB.2*large.2 < 0.925*large.2 := by
  norm_num [large,largeA,largeB]

theorem subset : region centre small ⊆ region centre large := by
  intro x hx
  exact ⟨hx.1.trans (by norm_num [small,large]),hx.2.trans (by norm_num [small,large])⟩

-- Order: A0p_RETURN, Bhalf_RETURN, Bthreehalf_RETURN, Czero_RETURN, Cquarter_RETURN.
-- The output endpoint integers in this file have denominator 2^160.
def endpoints (i : Fin 5) : (ℤ × ℤ) × (ℤ × ℤ) :=
  ![((534946726935521710670287860468692438135422977217,534946726935521710670287860468692438135422977226),
    (96420688945077518135133049375813142888370177535,96420688945077518135133049375813142888370179918)),
    ((534946726935521651748750338529397021395350694473,534946726935521651748750338529397021395350694481),
    (95978879472058056277732716968736048581752179768,95978879472058056277732716968736048581752182163)),
    ((534946726935521770068083731772883323244965972851,534946726935521770068083731772883323244965972859),
    (96865310758615976746948573400481137492432344724,96865310758615976746948573400481137492432347141)),
    ((534946726935521625333625054328588988949893120654,534946726935521625333625054328588988949893120664),
    (95780567254762104167075960734603587717497340492,95780567254762104167075960734603587717497342863)),
    ((534946726935522136632883673381806421449040390327,534946726935522136632883673381806421449040390337),
    (99592634550454801979057772374554948337100232994,99592634550454801979057772374554948337100235351))] i

def interval (p : ℤ × ℤ) (t : ℝ) := (p.1:ℝ)/2^160 ≤ t ∧ t ≤ (p.2:ℝ)/2^160
def saved (i : Fin 5) (x : Plane) :=
  interval (endpoints i).1 x.1 ∧ interval (endpoints i).2 x.2

theorem entry (i : Fin 5) (x : Plane) (hx : saved i x) : x ∈ region centre large := by
  suffices h : ∀ j : Fin 5,
      centre.1-large.1 < ((endpoints j).1.1:ℝ)/2^160 ∧
      ((endpoints j).1.2:ℝ)/2^160 < centre.1+large.1 ∧
      centre.2-large.2 < ((endpoints j).2.1:ℝ)/2^160 ∧
      ((endpoints j).2.2:ℝ)/2^160 < centre.2+large.2 by
    obtain ⟨a,b,c,d⟩ := h i
    obtain ⟨⟨p,q⟩,⟨r,s⟩⟩ := hx
    constructor <;> rw [abs_le] <;> constructor <;> linarith
  intro j
  fin_cases j <;> norm_num [endpoints,centre,large]

theorem common_limit {T : Plane → Plane}
    (hs : Evidence T centre small residual smallA smallB)
    (hl : Evidence T centre large residual largeA largeB) :
    ∃ a, Attracts T (region centre small) a ∧ Attracts T (region centre large) a ∧
    ∀ i x, saved i x → Tendsto (fun n : ℕ => T^[n] x) atTop (𝓝 a) := by
  obtain ⟨a,ha⟩ := attraction small_test hs
  obtain ⟨b,hb⟩ := attraction large_test hl
  have heq := hb.2.2.1 a (subset ha.1) ha.2.1
  subst b
  exact ⟨a,ha,hb,fun i x hx => hb.2.2.2 x (entry i x hx)⟩

end
end TriOctagon.ReturnData
