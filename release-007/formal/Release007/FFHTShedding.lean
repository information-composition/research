import Release007.FFHTTypeBounds

/-! The forward shedding map sends every atypical source type to a target
type whose mass dominates it by a uniform polynomial reserve. The chosen
witness can vary over a compact source simplex; compact_eventually produces
one sample-size threshold. -/
noncomputable section
open Set Finset Filter
open scoped BigOperators Topology
namespace Release007.StrictRaw.FFHT

variable {I X Y:Type} [Fintype I] [DecidableEq I]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

theorem forwardPay_cont_joint (p:Table I X) (q:Table I Y) (i:I) :
    Continuous (fun ab:(X→ℝ)×(Y→ℝ)=>forwardPay p q ab.1 ab.2 i) :=
  ((relEntropy_continuous (p i)).comp continuous_fst).sub
    ((relEntropy_continuous (q i)).comp continuous_snd)

/-- Uniform type-by-type forward reserve, before assigning a deterministic
target type per atypical source row. -/
theorem eventually_forward_rows [Nonempty I] [Nonempty X] [Nonempty Y]
    (p:Table I X) (q:Table I Y) (hp:Positive p) (hq:Positive q)
    (np:Normalized p) (nq:Normalized q) (tests:Tests p q)
    (rx:ℝ) (hrx:0<rx) :
    ∀ᶠ n:ℕ in atTop,∀ t:TypeClass X n,
      (∀i,rx≤dist (empirical t) (p i)) →
      ∃ u:TypeClass Y n,∀i,classLaw p n i t≤
        (tolerance I (TypeClass Y n)/typePolynomial X n)*classLaw q n i u := by
  classical
  let K:Set (X→ℝ):=stdSimplex ℝ X ∩ {a | ∀ i,rx≤dist a (p i)}
  have hK:IsCompact K:=by
    apply (isCompact_stdSimplex X).inter_right
    have he:{a:X→ℝ | ∀ i,rx≤dist a (p i)}=
      ⋂ i:I,{a:X→ℝ | rx≤dist a (p i)} := by ext a;simp
    rw [he]
    exact isClosed_iInter fun i=>isClosed_le continuous_const (continuous_id.dist continuous_const)
  let R : ℕ→(X→ℝ)→Prop := fun n a =>
    ∀ t:TypeClass X n,empirical t=a →
      ∃ u:TypeClass Y n,∀i,classLaw p n i t≤
        (tolerance I (TypeClass Y n)/typePolynomial X n)*classLaw q n i u
  have hall : ∀ᶠ n:ℕ in atTop,∀ a∈K,R n a := by
    apply compact_eventually K hK atTop R
    intro a ha
    have hne (i:I):a≠p i:=by
      intro he
      have hd:rx≤dist a (p i):=ha.2 i
      rw [he,dist_self] at hd
      linarith
    obtain ⟨b,hb,hpay⟩:=forward_strict p q hp hq np nq tests a ha.1 hne
    obtain ⟨c,hc,eps,heps,hmargin⟩:=
      payoff_ball_margin (forwardPay p q) (forwardPay_cont_joint p q) a b hpay
    refine ⟨Metric.ball a eps,Metric.ball_mem_nhds a heps,?_⟩
    filter_upwards [eventually_gt_atTop (0:ℕ),eventually_high_mass_type b hb eps heps,
      eventually_small_ratios I X Y c hc] with n hn htyp hsmall
    obtain ⟨u,hu,hMass⟩:=htyp
    intro a' ha'
    change ∀ t:TypeClass X n,empirical t=a'→∃ u:TypeClass Y n,∀i,classLaw p n i t≤
      (tolerance I (TypeClass Y n)/typePolynomial X n)*classLaw q n i u
    intro t ht
    refine ⟨u,fun i=>?_⟩
    have hdist:dist (empirical t) a<eps:=by
      rw [ht]
      exact ha'
    have hg:=hmargin (empirical t) (empirical u) hdist hu i
    change c≤relEntropy (empirical t) (p i)-relEntropy (empirical u) (q i) at hg
    have hrat:2*typePolynomial Y n*Real.exp (-(n:ℝ)*c)≤
        tolerance I (TypeClass Y n)/typePolynomial X n := by
      apply (le_div_iff₀ (typePolynomial_pos X n)).2
      convert hsmall using 1 <;> ring
    rw [classLaw_row p n i t,classLaw_row q n i u]
    exact (type_mass_ratio_of_gap (p i) (q i) (hp i) (hq i) b hb hn t u hMass.le c hg).trans
      (mul_le_mul_of_nonneg_right hrat (rowClassMass_support_pos (q i) u (fun y _=>hq i y)).le)
  filter_upwards [eventually_gt_atTop (0:ℕ),hall] with n hn hrows
  intro t ht
  exact hrows (empirical t) ⟨empirical_simplex hn t,ht⟩ t rfl

/-- A common row-stochastic fallback on all source types, with the tiny
uniform output load required by the exact TypeReserve filling lemma. -/
theorem eventually_shed [Nonempty I] [Nonempty X] [Nonempty Y]
    (p:Table I X) (q:Table I Y) (hp:Positive p) (hq:Positive q)
    (np:Normalized p) (nq:Normalized q) (tests:Tests p q)
    (rx:ℝ) (hrx:0<rx) :
    ∀ᶠ n:ℕ in atTop,∀ cls:TypeClass X n→Option I,
      (∀t,cls t=none→∀i,rx≤dist (empirical t) (p i)) →
      ∃ B:TypeClass X n→TypeClass Y n→ℝ,Stochastic B ∧
        ∀i y,outsideLoad (classLaw p n) cls B i y≤
          tolerance I (TypeClass Y n)*classLaw q n i y := by
  classical
  filter_upwards [eventually_forward_rows p q hp hq np nq tests rx hrx] with n hrows
  intro cls hcls
  let chosen:TypeClass X n→TypeClass Y n:=fun t=>
    if h:cls t=none then Classical.choose (hrows t (hcls t h))
    else Classical.choice (inferInstance:Nonempty (TypeClass Y n))
  have hchosen (t:TypeClass X n) (ht:cls t=none) (i:I):
      classLaw p n i t≤(tolerance I (TypeClass Y n)/typePolynomial X n)*
        classLaw q n i (chosen t) := by
    dsimp only [chosen]
    rw [dif_pos ht]
    exact Classical.choose_spec (hrows t (hcls t ht)) i
  let B:TypeClass X n→TypeClass Y n→ℝ:=fun t y=>if y=chosen t then 1 else 0
  have hB:Stochastic B:=by
    constructor
    · intro t y
      by_cases h:y=chosen t <;> simp [B,h]
    · intro t
      simp [B]
  refine ⟨B,hB,?_⟩
  intro i y
  let tol:=tolerance I (TypeClass Y n)
  let PX:=typePolynomial X n
  let Q:=classLaw q n i y
  have hPX:0<PX:=typePolynomial_pos X n
  have ht:0<tol:=tolerance_pos I (TypeClass Y n)
  have hQ:0<Q:=classLaw_pos q hq n i y
  have hnonneg:0≤(tol/PX)*Q:=by positivity
  unfold outsideLoad
  calc
    _≤∑ _t:TypeClass X n,(tol/PX)*Q:=by
      apply Finset.sum_le_sum
      intro t _
      by_cases h:cls t=none
      · simp only [if_pos h]
        by_cases hy:y=chosen t
        · simp only [B,if_pos hy,mul_one]
          dsimp only [Q,tol,PX]
          rw [hy]
          exact hchosen t h i
        · simp only [B,if_neg hy,mul_zero]
          exact hnonneg
      · simp only [if_neg h]
        exact hnonneg
    _=(Fintype.card (TypeClass X n):ℝ)*((tol/PX)*Q):=by simp [nsmul_eq_mul]
    _≤PX*((tol/PX)*Q):=mul_le_mul_of_nonneg_right (card_le_poly n) hnonneg
    _=tol*Q:=by field_simp [hPX.ne']
    _=_:=rfl

end Release007.StrictRaw.FFHT
#print axioms Release007.StrictRaw.FFHT.eventually_forward_rows
#print axioms Release007.StrictRaw.FFHT.eventually_shed
