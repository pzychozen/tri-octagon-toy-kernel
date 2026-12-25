module

public import TriOctagon.PhaseOrbit

/-! Push the first variation through the amplitude recurrence before
adding the new phase insertion. The four-monomial evolution follows by
differentiation and is independent of the omitted common coordinates. -/
@[expose] public section
noncomputable section
namespace TriOctagon.PhaseResponse
open Angular Filter Topology

def liftChange (j p : J) : Z :=
  (4*j.A^3*p.A, k*(2*j.A*p.A*j.X+j.A^2*p.X),
    2*j.X*p.X, k*(p.E+p.A*j.D+j.A*p.D))

def angleChange (j p : J) :=
  (p.R-p.X*j.D-j.X*p.D)/(2*j.A) - (j.R-j.X*j.D)*p.A/(2*j.A^2)

def addJ (p q : J) : J := ⟨p.C+q.C,p.X+q.X,p.E+q.E,p.A+q.A,p.D+q.D,p.R+q.R⟩
def baseline : J := ⟨0,0,0,0,0,0⟩

def amplitude (a ε : ℝ) (j : J) : J := ⟨1,
  (a-2*ε)*j.X - ε*k*j.A^2,
  (a-2*ε)*j.E - ε*(6*k*j.X^2 + 2*j.A*j.D + j.A^2*j.X/3),
  a*j.A,
  j.D - ε*(2*j.A*j.X/3 + k*j.A^3/3),
  a*j.R - ε*(2*j.X*j.D + 2*k*j.A*j.E + j.A*j.X^2/3 + 3*k*j.A^2*j.D)⟩

def amplitudeChange (a ε : ℝ) (j p : J) : J := ⟨0,
  (a-2*ε)*p.X - 2*ε*k*j.A*p.A,
  (a-2*ε)*p.E - ε*(12*k*j.X*p.X + 2*(p.A*j.D+j.A*p.D) + (2*j.A*p.A*j.X+j.A^2*p.X)/3),
  a*p.A,
  p.D - ε*(2*(p.A*j.X+j.A*p.X)/3 + k*j.A^2*p.A),
  a*p.R - ε*(2*(p.X*j.D+j.X*p.D) + 2*k*(p.A*j.E+j.A*p.E) +
    (p.A*j.X^2+2*j.A*j.X*p.X)/3 + 3*k*(2*j.A*p.A*j.D+j.A^2*p.D))⟩

theorem amplitude_step (a ε : ℝ) (n : ℕ) :
    jet a ε (n+1) = amplitude a ε (jet a ε n) := by
  obtain ⟨hx,hd,he,hr⟩ := recurrence a ε n
  have ha : (jet a ε (n+1)).A = a*(jet a ε n).A := by
    rw [(leading _ _ _).2,(leading _ _ _).2,pow_succ']
  have eta (j : J) : j = ⟨j.C,j.X,j.E,j.A,j.D,j.R⟩ := rfl
  rw [eta (jet a ε (n+1)),hx,hd,he,hr,ha,(leading _ _ _).1]
  rfl

theorem pushed (a ε : ℝ) (j p : J) :
    liftChange (amplitude a ε j) (amplitudeChange a ε j p) = T a ε (liftChange j p) := by
  simp only [liftChange,amplitude,amplitudeChange,T,Prod.mk.injEq]
  refine ⟨by ring,?_,?_,?_⟩ <;> ring_nf <;> simp only [ksq] <;> ring

set_option maxHeartbeats 1200000 in
theorem displaced {a : ℝ} (ha : a ≠ 0) (ε : ℝ) (j p : J) (hj : j.A ≠ 0) :
    angleChange (amplitude a ε j) (amplitudeChange a ε j p) - angleChange j p =
      L a ε (liftChange j p) := by
  simp only [angleChange,amplitude,amplitudeChange,L,liftChange]
  field_simp
  ring_nf
  simp only [ksq]
  ring

def change (a ε : ℝ) : ℕ → J
  | 0 => baseline
  | n+1 => addJ (amplitudeChange a ε (jet a ε n) (change a ε n)) (delta (jet a ε (n+1)))

def response (a ε : ℝ) (n : ℕ) := liftChange (jet a ε n) (change a ε n)
def shift (a ε : ℝ) (n : ℕ) := angleChange (jet a ε n) (change a ε n)

theorem vector_add (j p : J) :
    liftChange j (addJ p (delta j)) = liftChange j p + dVector j := by
  simp only [addJ,liftChange,dVector,dF]
  ext <;> simp only [Prod.fst_add,Prod.snd_add] <;> ring

theorem angle_add (j p : J) :
    angleChange j (addJ p (delta j)) = angleChange j p + dκ j := by
  simp only [addJ,angleChange,dκ,dK]
  ring

theorem variation {a : ℝ} (ha : a ≠ 0) (ε : ℝ) :
    Variation a ε (response a ε) (shift a ε) := by
  refine ⟨?_,?_,?_,?_⟩
  · simp [response,change,liftChange,baseline]
  · simp [shift,change,angleChange,baseline]
  · intro n
    rw [response,change,vector_add,(after_amplitude ha ε n).1,amplitude_step,pushed]
    rfl
  · intro n
    have hu : (jet a ε n).A ≠ 0 := by rw [(leading _ _ _).2]; exact pow_ne_zero _ ha
    rw [shift,change,angle_add,(after_amplitude ha ε n).2,amplitude_step,add_sub_right_comm,
      shift,displaced ha _ _ _ hu]
    rfl

theorem converges {a ε : ℝ} (h : Range a ε) :
    Tendsto (shift a ε) atTop (𝓝 (slope a ε)) :=
  variation_limit h (variation (h.r0.trans h.ra).ne' ε)

theorem historical_limit : Tendsto (shift (2/5) (1/20)) atTop (𝓝 (34494041501/849664304944)) := by
  rw [← historical.2.1]
  exact converges (by constructor <;> norm_num)

end TriOctagon.PhaseResponse
