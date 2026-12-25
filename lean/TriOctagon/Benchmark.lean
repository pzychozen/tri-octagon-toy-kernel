module

public import TriOctagon.Spatial
public import TriOctagon.Switch

/-!
# GM03 benchmark at the original and doubled separation

Use the same loads and actual moving moment along the native Fourier path.
The rational endpoints are the source's four brackets. Their signs are
recomputed on the exact scalar residual, independently of the stored labels.
-/

@[expose] public section
noncomputable section
namespace TriOctagon.Benchmark
open FourierBox GravityBox Spatial

def grav (s : ℝ) := 9 - mass s ^ 2
def moment (s : ℝ) := 3/200000000^2 * s^4 + Y s ^ 2
def proj (s : ℝ) := 3/200000000^2 * s^2 + Y 1 * Y s

theorem moment_sq (s : ℝ) : X s ^ 2 + Y s ^ 2 = moment s := by
  rw [X, mul_pow, cx, div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),moment]
  ring

theorem moment_dot (s : ℝ) : X 1 * X s + Y 1 * Y s = proj s := by
  unfold X cx proj
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  ring

theorem values :
    mass 1 = 135375001/50000000 ∧ moment 1 = 812250003/40000000000000000 ∧
    tilt (grav 1/100) (1000000*moment 1) 1 = 9250171622999999/15229687556250000 ∧
    critical (grav 1/100) (1000000*moment 1) =
      Real.sqrt (10153125037500000/4173609104249999) := by
  norm_num [critical,tilt,grav,mass,mass2,moment,Y,cy,vy]

inductive Pose where
  | parallel
  | transverse

open Pose

def n : Pose → Stores.V
  | parallel => Magnetic.along (Magnetic.axial Magnetic.endpoint)
  | transverse => Magnetic.zAxis

theorem unit (p : Pose) : Stores.dot (n p) (n p) = 1 := by
  cases p
  · exact Magnetic.orientations.2.2.1
  · exact Magnetic.orientations.1

def mag (p : Pose) (s : ℝ) :=
  match p with
  | parallel => moment s - 3 * (proj s)^2 / moment 1
  | transverse => moment s

theorem direction (p : Pose) (s : ℝ) :
    X s ^ 2 + Y s ^ 2 - 3 * (n p 0 * X s + n p 1 * Y s)^2 = mag p s := by
  rw [moment_sq]
  cases p with
  | transverse => norm_num [mag,n,Magnetic.zAxis]
  | parallel =>
    have hp : 0 < moment 1 := by rw [values.2.1]; norm_num
    have h0 : Magnetic.axial Magnetic.endpoint 0 = X 1 := by
      norm_num [Magnetic.axial,Magnetic.exposed.1,X,cx]
    have h1 : Magnetic.axial Magnetic.endpoint 1 = Y 1 := by
      norm_num [Magnetic.axial,Magnetic.exposed.2.1,Y,cy,vy]
    rw [n,Magnetic.along,Magnetic.along,h0,h1, Magnetic.dot_axial,
        Magnetic.exposed.2.2,← values.2.1, mag,← moment_dot]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_pow, Real.sq_sqrt hp.le]
    ring

def a (r : ℝ) := 1/(100*r)
def b (r : ℝ) := 1000000/r^3
def data (p : Pose) (r : ℝ) := coeff (a r) (b r) (n p 0) (n p 1)
def test (p : Pose) (r s : ℝ) :=
  4*s*(s-1) + a r * grav s + b r * mag p s

theorem allowed (p : Pose) {r : ℝ} (hr : 1 ≤ r) :
    Range (a r) (b r) (n p 0) (n p 1) := by
  have h : 0 < r := by linarith
  apply coverage _ _ (unit p)
  · refine ⟨by unfold a; positivity, ?_⟩
    rw [a,div_le_iff₀ (by positivity)]
    linarith
  · refine ⟨by unfold b; positivity, ?_⟩
    rw [b,div_le_iff₀ (by positivity)]
    linarith [one_le_pow₀ hr (n := 3)]

theorem exact_test (p : Pose) (r s : ℝ) :
    4*s*FourierBox.residual (data p r) s s = test p r s := by
  rw [data, scalar, test, ← direction, change, pair, pair, grav,
    show mass 0 = 3 by simp [mass], show X 0 = 0 by simp [X], show Y 0 = 0 by simp [Y]]
  ring

def encloses (p : Pose) (r l u : ℝ) :=
  (∃! s, s ∈ box ∧ FourierBox.residual (data p r) s s = 0) ∧
  u-l = (1:ℝ)/2^100 ∧
  ∀ s ∈ box, FourierBox.residual (data p r) s s = 0 → l < s ∧ s < u

theorem bracket {p : Pose} {r l u : ℝ} (hr : 1 ≤ r) (hl : l ∈ box) (hu : u ∈ box)
    (hw : u-l = (1:ℝ)/2^100) (h₁ : test p r l < 0) (h₂ : 0 < test p r u) :
    encloses p r l u := by
  have h : Bounds (data p r) := limits (allowed p hr)
  let f := fun s => FourierBox.residual (data p r) s s
  have hm : StrictMonoOn f box := strict h
  have hlo : f l < 0 := by
    rw [← exact_test] at h₁
    exact neg_of_mul_neg_right h₁ (by linarith [hl.1])
  have hhi : 0 < f u := by
    rw [← exact_test] at h₂
    exact pos_of_mul_pos_right h₂ (by linarith [hu.1])
  refine ⟨?_,hw,?_⟩
  · obtain ⟨⟨x,y⟩,⟨hx,hy,fx,fy⟩,_⟩ := unique_pair (allowed p hr)
    change x ∈ box at hx
    change y ∈ box at hy
    change FourierBox.residual (data p r) x y = 0 at fx
    obtain rfl := symmetric h hx hy fx fy
    exact ⟨x,⟨hx,fx⟩,fun z hz => hm.injOn hz.1 hx (hz.2.trans fx.symm)⟩
  · intro s hs he
    change f s = 0 at he
    exact ⟨(hm.lt_iff_lt hl hs).mp (hlo.trans_eq he.symm),
      (hm.lt_iff_lt hs hu).mp (he.trans_lt hhi)⟩

theorem start_parallel : encloses parallel 1
    (637651207066292470573884753071/633825300114114700748351602688)
    (1275302414132584941147769506143/1267650600228229401496703205376) := by
  apply bracket <;> norm_num [box,test,a,b,grav,mass,mass2,mag,moment,proj,Y,cy,vy]

theorem start_transverse : encloses transverse 1
    (19624594118441089475905441899/19807040628566084398385987584)
    (1255974023580229726457948281537/1267650600228229401496703205376) := by
  apply bracket <;> norm_num [box,test,a,b,grav,mass,mass2,mag,moment,Y,cy,vy]

theorem doubled_parallel : encloses parallel 2
    (316653186434366386299124964597/316912650057057350374175801344)
    (1266612745737465545196499858389/1267650600228229401496703205376) := by
  apply bracket <;> norm_num [box,test,a,b,grav,mass,mass2,mag,moment,proj,Y,cy,vy]

theorem doubled_transverse : encloses transverse 2
    (632101131168840401254847618207/633825300114114700748351602688)
    (1264202262337680802509695236415/1267650600228229401496703205376) := by
  apply bracket <;> norm_num [box,test,a,b,grav,mass,mass2,mag,moment,Y,cy,vy]

theorem gravity_sign {s : ℝ} (hs : s ∈ box) : 0 < grav s := by
  have lo := hs.1
  have hi := hs.2
  have hm : 0 < mass s := by unfold mass mass2; nlinarith
  have hu : mass s < 3 := by unfold mass mass2; nlinarith
  unfold grav
  nlinarith

theorem identified {s t : ℝ} (hs : s ∈ box) (ht : t ∈ box)
    (hr : FourierBox.residual (data parallel 1) s s = 0) :
    0 < grav s * mag transverse t - mag parallel s * grav t := by
  have h₁ : 1 < s := by linarith [(start_parallel.2.2 s hs hr).1]
  have hp : mag parallel s < 0 := by
    have he := exact_test parallel 1 s
    rw [hr,test,a,b] at he
    nlinarith [gravity_sign hs]
  have ht' : 0 < t := by linarith [ht.1]
  have hq : 0 < mag transverse t := by
    rw [mag,moment]
    positivity
  exact Switch.signed_rank (gravity_sign hs) hp (gravity_sign ht) hq

end TriOctagon.Benchmark
