module

public import TriOctagon.CriticalHost

/-! Certified M2 host, critical multiplier and endpoint parameter for Paper G.
The accepted dyadic M2 seed is a consequence of the refined calculation. -/
@[expose] public section
namespace TriOctagon.CriticalSeed
open Strip
open CriticalGrid (enclosed enclose)
open CriticalHost (scale scale_pos box bracket)
open FlipArithmetic (E val Host)
open FlipJet (Mu m₁ critical)

def mLo : ℤ :=
  3069956148071670476567892406065402694533811122127650177014758647333765905010370073656633533969585886052247291908164270279984776622492342730400820647598306732219060984890560935003021813355973886392813817091034846745635553243365439109774319221581876806834848564358606112697425510213891055405380266726145688440707577595374534530683807788733544478745783112725978067210407810072093591472191801871908484814247765505580821905009107
def critLo : ℤ :=
  2602935111005810722622674949358187184558897722620347250807445279632189219446861987010972731273639596383788150269465232007899396814037222078553197486154896442530002251679876604450242065280585256089979083175760298632191055838002758947407792309216960581504766934934334266569601630012716395090529341269500017496007417859760382542863972564511433139255921442252844012358119389726847829145297878832942698748229450973907730302873724
def lamLo : ℤ :=
  2638351469025341116410184635357387036245082932984107371028809955892854326694300347199738117673522298854481779110637711104050290312114634695775823572787155869005421226196651580634541814351379561621678050667897900648618873361489946478176766676639768450300586318605193394683439734802340786930375266316291938143128600431230164832156500475826945990037210426073090821628384964073458322773906666981015143576403823558817791446494045
def endpoint : E := critical + E.rat 1 200

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem test :
    enclosed scale box m₁ (2^1408) (mLo,mLo+1) ∧
    enclosed scale box critical (2^1408) (critLo,critLo+1) ∧
    enclosed scale box endpoint (2^1408) (lamLo,lamLo+1) ∧
    enclosed scale box m₁ T StripCase.mM2 := by
  decide +kernel

variable {x : BranchChart.U} (hx : Host x) (fx : Mu x x = x)
include hx fx

theorem seed : StripCase.Seed x (val x m₁) :=
  ⟨hx,enclose scale_pos (bracket hx fx) (by decide +kernel) test.2.2.2⟩

theorem multiplier : In (mLo,mLo+1) (val x m₁ * (2:ℝ)^1408) := by
  simpa only [Int.cast_pow,Int.cast_ofNat] using
    enclose scale_pos (bracket hx fx) (by decide +kernel) test.1

theorem critical_parameter :
    In (critLo,critLo+1) (((1 + 1 / val x m₁) / 9) * (2:ℝ)^1408) := by
  have hc := enclose scale_pos (bracket hx fx) (by decide +kernel) test.2.1
  rw [critical,FlipArithmetic.val_div,FlipArithmetic.val_add,FlipArithmetic.val_one,
    FlipArithmetic.val_div,FlipArithmetic.val_one,FlipArithmetic.val_nat] at hc
  simpa only [Int.cast_pow,Int.cast_ofNat,Nat.cast_ofNat] using hc

theorem parameter :
    In (lamLo,lamLo+1) (((1 + 1 / val x m₁) / 9 + 1/200) * (2:ℝ)^1408) := by
  have hc := enclose scale_pos (bracket hx fx) (by decide +kernel) test.2.2.1
  have ht : val x (E.rat 1 200) = 1/200 := by norm_num [val]
  rw [endpoint,FlipArithmetic.val_add,ht,critical,FlipArithmetic.val_div,FlipArithmetic.val_add,
    FlipArithmetic.val_one,FlipArithmetic.val_div,FlipArithmetic.val_one,FlipArithmetic.val_nat] at hc
  simpa only [Int.cast_pow,Int.cast_ofNat,Nat.cast_ofNat] using hc

end TriOctagon.CriticalSeed
