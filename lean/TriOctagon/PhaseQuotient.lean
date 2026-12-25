module

public import TriOctagon.PhaseArctan
public import TriOctagon.PhaseJoint

/-! A sufficient version of the Appendix D hypotheses stated directly
for normalized numerators and denominators on a common chart. -/
@[expose] public section
noncomputable section
namespace TriOctagon.PhaseResponse
open Angular AngularWindow Filter Topology Asymptotics

variable {K U V : Set ℂ} [CompactSpace K] {A : Family (ℂ × ℂ)}
  {F : ℕ → ℂ → C(K, ℂ)}

structure Scaled (A : Family (ℂ × ℂ)) (F : ℕ → ℂ → C(K, ℂ)) (U : Set ℂ) : Prop where
  small : A.M ≤ 1/8
  domain : ∀ r ∈ U, ∀ t ∈ K, (r,t) ∈ A.domain
  angle : ∀ n r, r ∈ U → ∀ t : K,
    F n r t = Complex.arctan (A.n n (r,t) / A.d n (r,t))

theorem Scaled.uniform (s : Scaled A F U) :
    ∃ P : ℂ → C(K, ℂ), (∀ r ∈ U, ∀ t : K, P r t = Complex.arctan (A.N (r,t) / A.D (r,t))) ∧
      TendstoUniformlyOn F P atTop U := by
  classical
  let B (r : ℂ) (t : K) := Complex.arctan (A.N (r,t) / A.D (r,t))
  have h := Metric.tendstoUniformlyOn_iff.mp (uniform_angle A s.small)
  have hc (r : ℂ) (hr : r ∈ U) : Continuous (B r) := by
    have he : TendstoUniformly (fun n t => F n r t) (B r) atTop := by
      rw [Metric.tendstoUniformly_iff]
      intro ε hε
      filter_upwards [h ε hε] with n hn t
      rw [s.angle n r hr t]
      exact hn _ (s.domain r hr t t.property)
    exact he.continuous (Eventually.of_forall (fun n => (F n r).continuous)).frequently
  let P (r : ℂ) : C(K, ℂ) := if h : r ∈ U then ⟨B r,hc r h⟩ else 0
  have he (r : ℂ) (hr : r ∈ U) (t : K) : P r t = B r t := by simp [P,hr]
  refine ⟨P,he,Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε hε
  filter_upwards [h (ε/2) (by positivity)] with n hn r hr
  apply lt_of_le_of_lt _ (half_lt_self hε)
  rw [ContinuousMap.dist_le (by positivity)]
  intro t
  rw [he r hr t,s.angle n r hr t]
  exact (hn _ (s.domain r hr t t.property)).le

omit [CompactSpace K] in
theorem Scaled.seed_slice (s : Scaled A F U) (w : Window K V)
    (n : ℕ) (r : ℂ) (hr : r ∈ U)
    (hn : DifferentiableOn ℂ (fun z => A.n n (r,z)) V)
    (hd : DifferentiableOn ℂ (fun z => A.d n (r,z)) V) :
    DifferentiableOn ℂ (read (F n r)) V := by
  have hp (t : ℂ) (ht : t ∈ V) := s.domain r hr t (w.sub ht)
  have he := hn.div hd (fun t ht => norm_pos_iff.mp
    (lt_of_lt_of_le (by norm_num) (safe A n (hp t ht)).1))
  have hc : DifferentiableOn ℂ
      (fun t => Complex.arctan (A.n n (r,t) / A.d n (r,t))) V :=
    fun t ht => (arctan_holomorphic (lt_of_le_of_lt
      (ratio_small A s.small n (hp t ht)).1 (by norm_num))).comp_differentiableWithinAt
        t (g := Complex.arctan) (f := (fun z => A.n n (r,z)) / fun z => A.d n (r,z)) (he t ht)
  apply hc.congr
  intro t ht
  rw [read_apply _ (w.sub ht)]
  exact s.angle n r hr ⟨t,w.sub ht⟩

def MatchRatio (A : Family (ℂ × ℂ)) (g ε φ : ℝ) :=
  ∀ n, ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ᶠ r : ℝ in 𝓝 0,
    A.n n (r,t) / A.d n (r,t) =
    ((-measure (run g ε φ n t r) (q φ) / measure (run g ε φ n t r) (perp φ) : ℝ) : ℂ)

omit [CompactSpace K] in
theorem Scaled.real {g ε φ : ℝ} (s : Scaled A F U) (w : Window K V)
    (ho : IsOpen U) (hu : 0 ∈ U) (hm : MatchRatio A g ε φ) (n : ℕ) :
    Agrees (F n) g ε φ n := by
  have ht : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝 0) (𝓝 0) := by
    simpa using Complex.continuous_ofReal.tendsto 0
  filter_upwards [hm n,(ht.eventually (w.opened.eventually_mem w.zero)).filter_mono
    nhdsWithin_le_nhds] with t he hs
  filter_upwards [he,ht.eventually (ho.eventually_mem hu)] with r hr hr'
  rw [read_apply _ (w.sub hs),s.angle n r hr' ⟨t,w.sub hs⟩]
  simp only [hr,Angular.angle,Complex.ofReal_arctan]

theorem scaled_exchange {g ε φ : ℝ} (hr : Range (1-3*g) ε)
    (w : Window K V) (ho : IsOpen U) (hu : 0 ∈ U)
    (s : Scaled A F U) (hm : MatchRatio A g ε φ)
    (hp : ∀ n, DifferentiableOn ℂ (F n) U)
    (hn : ∀ n r, r ∈ U → DifferentiableOn ℂ (fun z => A.n n (r,z)) V)
    (hd : ∀ n r, r ∈ U → DifferentiableOn ℂ (fun z => A.d n (r,z)) V) :
    ∃ P : ℂ → C(K, ℂ), (∀ r ∈ U, ∀ t : K, P r t = Complex.arctan (A.N (r,t)/A.D (r,t))) ∧
    TendstoUniformlyOn F P atTop U ∧
    fourth (P 0) = ((constantTerm (1-3*g) ε * Real.sin (6*φ) : ℝ) : ℂ) ∧
    HasDerivAt (fun z => fourth (P z)) ((Angular.slope (1-3*g) ε * Real.sin (6*φ) : ℝ) : ℂ) 0 ∧
    (fun z => fourth (P z) -
      (constantTerm (1-3*g) ε + z * Angular.slope (1-3*g) ε : ℂ) * Real.sin (6*φ))
      =O[𝓝 0] (fun z : ℂ => ‖z‖^2) := by
  obtain ⟨P,hq,hc⟩ := s.uniform
  exact ⟨P,hq,hc,limit_coefficient hr w ho hu hp
    (fun n r h => s.seed_slice w n r h (hn n r h) (hd n r h))
    (s.real w ho hu hm) hc.tendstoLocallyUniformlyOn⟩

end TriOctagon.PhaseResponse
