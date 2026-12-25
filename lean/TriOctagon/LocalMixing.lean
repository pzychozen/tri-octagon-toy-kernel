module

public import TriOctagon.Plateaus

/-! Seed Explorer and Infinity on the incoming directed graph of Volume II. -/

@[expose] public section
noncomputable section
namespace TriOctagon.LocalMixing
open Plateaus

variable {ι : Type*}

section Counting
variable [DecidableEq ι]

def Five (G : Finset ι) (N : ι → Finset ι) :=
  ∀ i ∈ G, (N i).card = 5 ∧ i ∉ N i ∧ N i ⊆ G

theorem minimum_six {G : Finset ι} {N : ι → Finset ι} (hn : G.Nonempty) (h : Five G N) :
    6 ≤ G.card := by
  obtain ⟨i,hi⟩ := hn
  obtain ⟨hc,he,hs⟩ := h i hi
  have hp := Finset.card_le_card (Finset.insert_subset hi hs)
  rwa [Finset.card_insert_of_notMem he,hc] at hp

theorem six_complete {G : Finset ι} {N : ι → Finset ι} (hg : G.card = 6) (h : Five G N) :
    (∀ i ∈ G, N i = G.erase i) ∧ (∑ i ∈ G, (N i).card) = 30 := by
  constructor
  · intro i hi
    obtain ⟨hc,he,hs⟩ := h i hi
    exact Finset.eq_of_subset_of_card_le
      (fun j hj => Finset.mem_erase.mpr ⟨by rintro rfl; exact he hj, hs hj⟩)
      (by rw [hc,Finset.card_erase_of_mem hi,hg])
  · calc
      _ = ∑ _ ∈ G, 5 := Finset.sum_congr rfl (fun i hi => (h i hi).1)
      _ = _ := by simp [hg]

end Counting

def avg (N : Finset ι) (w r : ι → ℝ) := ∑ j ∈ N, w j * r j
def blend (N : Finset ι) (w r : ι → ℝ) (i : ι) := 0.85*r i + 0.15*avg N w r
def normalize (A b : ℝ) (r : ι → ℝ) (j : ι) := (r j - b)/A
def seed (N : Finset ι) (w r : ι → ℝ) (a : ℝ) (i : ι) := C (a*blend N w r i)

theorem normalize_step (N : Finset ι) (w r : ι → ℝ) (i : ι) (b : ℝ)
    {a A : ℝ} (ha : 0 < a) (hA : 0 < A) (hw : ∑ j ∈ N, w j = 1)
    (hc : a*blend N w r i ∈ Set.Icc f h) :
    (seed N w r a i - (a*b+ε))/(a*A) = blend N w (normalize A b r) i := by
  have hp : 0 < a*blend N w r i := f_pos.trans_le hc.1
  have he : seed N w r a i = a*blend N w r i + ε := by
    rw [seed,positive hp,cap,max_eq_right (by linarith [hc.1,show f = u-ε by rfl]),
      min_eq_right (by linarith [hc.2,show h = v-ε by rfl])]
  have hm : avg N w (normalize A b r) = (avg N w r - b)/A := by
    simp only [avg,normalize,div_eq_mul_inv,← mul_assoc,mul_sub,
      Finset.sum_sub_distrib,← Finset.sum_mul,hw,one_mul]
  rw [he,blend,blend,hm,normalize]
  field_simp
  ring

theorem within (N : Finset ι) (w z : ι → ℝ) (i : ι) {L U : ℝ}
    (hw : ∑ j ∈ N, w j = 1) (hp : ∀ j ∈ N, 0 ≤ w j)
    (hz : ∀ j, z j ∈ Set.Icc L U) : blend N w z i ∈ Set.Icc L U := by
  have hl : L ≤ avg N w z := by
    calc
      _ = ∑ j ∈ N, w j * L := by rw [← Finset.sum_mul,hw,one_mul]
      _ ≤ _ := Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hz j).1 (hp j hj)
  have hu : avg N w z ≤ U := by
    calc
      _ ≤ ∑ j ∈ N, w j * U :=
        Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hz j).2 (hp j hj)
      _ = _ := by rw [← Finset.sum_mul,hw,one_mul]
  unfold blend
  constructor <;> linarith [(hz i).1,(hz i).2]

theorem seed_interval (N : Finset ι) (w r : ι → ℝ) (i : ι) (b : ℝ)
    {a A L U : ℝ} (ha : 0 < a) (hA : 0 < A) (hw : ∑ j ∈ N, w j = 1)
    (hp : ∀ j ∈ N, 0 ≤ w j) (hc : a*blend N w r i ∈ Set.Icc f h)
    (hz : ∀ j, normalize A b r j ∈ Set.Icc L U) :
    (seed N w r a i - (a*b+ε))/(a*A) ∈ Set.Icc L U := by
  rw [normalize_step N w r i b ha hA hw hc]
  exact within N w _ i hw hp hz

def infinity (N : Finset ι) (w R D : ι → ℝ) (a b g : ℝ) (i : ι) :=
  (C (a*(R i + 0.15*(avg N w R-R i) + g*D i)),
   C (b*(D i + 0.075*(avg N w D-D i) + g*R i)))

private theorem constant_avg (N : Finset ι) (w r : ι → ℝ) (z : ℝ)
    (hw : ∑ j ∈ N, w j = 1) (hz : ∀ j ∈ N, r j = z) : avg N w r = z := by
  calc
    _ = ∑ j ∈ N, w j * z := Finset.sum_congr rfl fun j hj => by rw [hz j hj]
    _ = _ := by rw [← Finset.sum_mul,hw,one_mul]

theorem infinity_uniform (G : Finset ι) (N : ι → Finset ι) (w : ι → ι → ℝ)
    (R D : ι → ℝ) (r d a b g : ℝ) (hs : ∀ i ∈ G, N i ⊆ G)
    (hw : ∀ i ∈ G, ∑ j ∈ N i, w i j = 1)
    (hr : ∀ j ∈ G, R j = r) (hd : ∀ j ∈ G, D j = d) :
    ∀ i ∈ G, infinity (N i) (w i) R D a b g i = (C (a*(r+g*d)),C (b*(d+g*r))) := by
  intro i hi
  have hR := constant_avg (N i) (w i) R r (hw i hi) (fun j hj => hr j (hs i hi hj))
  have hD := constant_avg (N i) (w i) D d (hw i hi) (fun j hj => hd j (hs i hi hj))
  simp [infinity,hR,hD,hr i hi,hd i hi]

end TriOctagon.LocalMixing
