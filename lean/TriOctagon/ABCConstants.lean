module

public import TriOctagon.ABCConstRel
public import TriOctagon.CriticalHost

/-! Unit-width dyadic enclosures of the fixed inputs used by every ABC patch.
The integer literals are candidate lower endpoints. Each endpoint pair must
enclose the indicated expression evaluated from the proved M2 host bracket. -/
@[expose] public section
namespace TriOctagon.ABC
open FlipArithmetic
open Strip (Cell In)

namespace ConstantGrid

def row (a b c : ℤ) (i : Site) : ℤ :=
  if i = 0 then a else if i = 1 then b else c

def coupling : ℤ := 1255420347077336152767157884641533283220471088892806902579

def lower : Params ℤ where
  u := row
    9757552631246628663754583685316595002008509692471407523787
    9876524517349246012272500681594394222161355119244760579483
    13093657423141658287373213568829385555624032840917574160085
  M i j := if i = j then row
    3321726051138242958002831100632527095680384836052913785079
    3372448989653733745615228421433826951493506953292464489546
    4394585708591227499131573666178086275345217529460329868716 i else coupling
  JR i j := if i = j then row
    1804945897412043881021967051727614946108092430355496488472
    1818455751151733204598449952359182888961781161203633911341
    1663327367690187435200178646717847512136581941184650820623 i else coupling
  V b := if b then row
    3026829389902260689173143365695001983314884484890594542482
    3063734914785040545733617958028751687508699025550719688723
    (-4566600312348945641526311331912149327411862943364687103367)
    else row
    4465394626956485422446409876390045120479211984092192038128
    (-4411604812530540977726590749046129232009929765464279880374)
    0
  ve := row
    2921059923408581720568898888292746449693114906811587644127
    3166558470505690756942079634077933675967641307956221320612
    (-4565339261557610715527692136937362608708668319414912375073)
  vp := row
    (-4535289875397623573894701752405664139325968799221321517777)
    4338390957818830515799831822719764973706183145652753318558
    107311880172223195631317798325286651698882024739562345045
  perp b := if b then -147507454820407255393280617088909589093474281950778965452
    else -6275368335577353560179527989166315167322783644011321407927
  lc := 2306686714283749481541753207268447561406231816381201368401
  ep := 313855086769334038191789471160383320805117772223201725644

end ConstantGrid

def intervals : Params Cell := ConstantGrid.lower.map fun n => (n,n+1)

def checks (a : Cell) (e : E) : Prop :=
  CriticalGrid.enclosed CriticalHost.scale CriticalHost.box e (2^192) a

instance (a : Cell) (e : E) : Decidable (checks a e) := by unfold checks; infer_instance

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem checked_constants : Params.Rel checks intervals inputs := by
  constructor <;> decide +kernel

theorem constants {u : U} (hu : Host u) (fx : FlipJet.Mu u u = u) :
    Params.Rel (fun a x => In a (x * ((2^192 : ℤ) : ℝ))) intervals (params u) := by
  have h := checked_constants
  have m {a : Cell} {e : E} (he : checks a e) : In a (val u e * ((2^192 : ℤ) : ℝ)) :=
    CriticalGrid.enclose CriticalHost.scale_pos (CriticalHost.bracket hu fx)
      (by decide +kernel : (0:ℤ) < 2^192) he
  exact ⟨fun i => m (h.u i), fun i j => m (h.M i j), fun i j => m (h.JR i j),
    fun b i => m (h.V b i), fun i => m (h.ve i), fun i => m (h.vp i),
    fun b => m (h.perp b), m h.lc, m h.ep⟩

end TriOctagon.ABC
