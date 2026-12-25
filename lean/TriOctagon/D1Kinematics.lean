module

public import TriOctagon.D1KickTaylor

/-! Real and imaginary jets in the unit reference chart. The prestage
rotation is imposed by the solved residual. -/
@[expose] public section
noncomputable section
namespace TriOctagon.D1
open Filter Topology

def C (w : ℝ → ℂ) (u v y z : ℝ) := ∃ r s,
  J (fun t => (w t).re) 1 u y r ∧ J (fun t => (w t).im) 0 v z s

variable {F G : ℝ → ℂ} {U V : ℝ → ℝ} {u v y z a b c d p q : ℝ}

theorem J.analytic (ha : J U u v y z) : AnalyticAt ℝ U 0 := by
  obtain ⟨r,hr,he⟩ := ha
  refine AnalyticAt.congr (f := fun t => u + t*v + t^2*y + t^3*z + t^4*r t) ?_
    (EventuallyEq.symm he)
  apply ContDiffAt.analyticAt
  have := hr.contDiffAt (n := ⊤)
  fun_prop

theorem J.base (ha : J U u v y z) : U 0 = u := by
  obtain ⟨_,_,he⟩ := ha; simpa using he.self_of_nhds

theorem C.origin (hf : C F u v y z) : F 0 = 1 := by
  obtain ⟨_,_,hr,hi⟩ := hf
  exact Complex.ext hr.base hi.base

theorem C.intensity (hf : C F u v y z) :
    ∃ m, J (fun t => Complex.normSq (F t)) 1 (2*u) (2*y+u^2+v^2) m := by
  obtain ⟨_,_,hr,hi⟩ := hf
  have he := (hr.mul hr).add (hi.mul hi)
  exact ⟨_,he.change (by ring) (by ring) (by ring) rfl⟩

theorem C.norm (hf : C F u v y z) (ha : AnalyticAt ℝ F 0) :
    ∃ c d, J (fun t => ‖F t‖) 1 u c d := by
  have he : F 0 = 1 := hf.origin
  obtain ⟨e,c,d,hn⟩ := J.expand (ha.contDiffAt.norm ℂ (by simp [he])).analyticAt
  simp only [he,norm_one] at hn
  obtain ⟨_,hi⟩ := hf.intensity
  have h := (hn.mul hn).matching hi (fun _ => by rw [← pow_two,Complex.sq_norm])
  have : e = u := by linarith only [h.2.1]
  exact ⟨c,d,by rwa [this] at hn⟩

theorem C.pair (hf : C F u v y z) (hg : C G a b c d)
    (ha : AnalyticAt ℝ F 0) (hb : AnalyticAt ℝ G 0) :
    ∃ m, J (fun t => triple (F t) (G t)) 0 (3*(b-v)) (3*((d-a*b)-(z-u*v))) m := by
  obtain ⟨_,_,n⟩ := hf.norm ha
  obtain ⟨_,_,p⟩ := hg.norm hb
  obtain ⟨_,_,hr,hi⟩ := hf
  obtain ⟨_,_,hs,hj⟩ := hg
  have T := (hr.mul hj).sub (hs.mul hi)
  have B := n.mul p
  have h0 : ‖F 0‖*‖G 0‖ ≠ 0 := by rw [n.base,p.base]; norm_num
  obtain ⟨r,s,l,hK⟩ := J.expand (T.analytic.div B.analytic h0)
  change J (fun t => sine (F t) (G t)) _ r s l at hK
  have h0' : sine (F 0) (G 0) = 0 := by simp only [sine,hr.base,hs.base,hi.base,hj.base]; ring
  change J _ (sine (F 0) (G 0)) _ _ _ at hK
  rw [h0'] at hK
  have hj := hK
  have hp := (hj.mul B).coeff T (by
    filter_upwards [B.analytic.continuousAt.eventually_ne h0] with t ht
    exact div_mul_cancel₀ _ ht)
  have he : r = b-v := by linarith only [hp.2.1]
  rw [he] at hj hp
  have hh : s = (d-a*b)-(z-u*v) := by linarith only [hp.2.2.1]
  rw [hh] at hj
  have ht := (hj.scale 3).sub ((((hj.mul hj).mul hj)).scale 4)
  refine ⟨_,(ht.change (by ring) (by ring) (by ring) rfl).congr ?_⟩
  exact Eventually.of_forall fun t => by unfold triple; ring

theorem C.product (hf : C F u v y z) (hg : J U 0 a b c) (h : ℝ) :
    (∃ m, J (fun t => (F t * E h (U t)).re) 0 0 (h*a^2/2-v*a) m) ∧
    (∃ m, J (fun t => (F t * E h (U t)).im) 0 a (b+u*a) m) := by
  obtain ⟨_,_,hr,hi⟩ := hf
  have hA := (exponential h).1.compose hg hg.analytic
  have hB := (exponential h).2.compose hg hg.analytic
  have hx := (hr.mul hA).sub (hi.mul hB)
  have hy := (hr.mul hB).add (hi.mul hA)
  simp only [Complex.mul_re,Complex.mul_im]
  exact ⟨⟨_,hx.change (by ring) (by ring) (by ring) rfl⟩,
    ⟨_,hy.change (by ring) (by ring) (by ring) rfl⟩⟩

theorem C.prestage (hf : C F u v y z) (hg : J U 0 a b c) (h : ℝ)
    (he : ∀ᶠ t in 𝓝 0, G t = F t - h*(F t * E h (U t))) :
    C G u (v-h*a) (y-h*(h*a^2/2-v*a)) (z-h*(b+u*a)) := by
  obtain ⟨⟨_,hx⟩,⟨_,hy⟩⟩ := hf.product hg h
  obtain ⟨_,_,hr,hi⟩ := hf
  refine ⟨_,_,((hr.sub (hx.scale h)).change (by ring) (by ring) rfl rfl).congr ?_,
    ((hi.sub (hy.scale h)).change (by ring) rfl rfl rfl).congr ?_⟩
  · filter_upwards [he] with t ht; simp [ht,Complex.mul_re]
  · filter_upwards [he] with t ht; simp [ht,Complex.mul_im]

end TriOctagon.D1
