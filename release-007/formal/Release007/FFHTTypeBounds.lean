import Release007.FFHTTypeConcentration
import Release007.InductionFFHTData

/-! Shared local-to-type inequalities for both shedding and supply.
The tolerance is the finite exact filling threshold, not an approximation
of the final channel. -/
noncomputable section
open Set Finset Filter
open scoped BigOperators Topology
namespace Release007.StrictRaw.FFHT

theorem payoff_ball_margin {A B J:Type*} [PseudoMetricSpace A] [PseudoMetricSpace B]
    [Fintype J] [Nonempty J] (pay:A→B→J→ℝ)
    (hcont:∀j,Continuous (fun z:A×B=>pay z.1 z.2 j))
    (a:A) (b:B) (hpay:∀j,0<pay a b j) :
    ∃ c>0,∃ eps>0,∀ a' b',dist a' a<eps→dist b' b<eps→∀j,c≤pay a' b' j := by
  classical
  obtain ⟨j0,_,hmin⟩:=Finset.exists_min_image (univ:Finset J) (pay a b) Finset.univ_nonempty
  let c:ℝ:=pay a b j0/2
  have hc:0<c:=div_pos (hpay j0) (by norm_num)
  have hc' (j:J):c<pay a b j:=by
    have H:=hmin j (Finset.mem_univ _)
    dsimp [c]
    linarith [hpay j0]
  let S:Set (A×B):=⋂ j:J,{z:A×B | c<pay z.1 z.2 j}
  have hS:IsOpen S:=isOpen_iInter_of_finite fun j=>isOpen_lt continuous_const (hcont j)
  have hmem:(a,b)∈S:=by
    apply Set.mem_iInter.mpr
    exact fun j=>hc' j
  obtain ⟨eps,heps,hball⟩:=Metric.isOpen_iff.mp hS (a,b) hmem
  refine ⟨c,hc,eps,heps,?_⟩
  intro a' b' ha hb j
  have hpair:(a',b')∈Metric.ball (a,b) eps:=by
    rw [Metric.mem_ball,Prod.dist_eq]
    exact max_lt_iff.mpr ⟨ha,hb⟩
  have H:=Set.mem_iInter.mp (hball hpair) j
  exact (show c<pay a' b' j from H).le

theorem type_mass_ratio_of_gap {X Y:Type}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (r:X→ℝ) (s:Y→ℝ) (hr:∀x,0<r x) (hs:∀y,0<s y)
    (aux:Y→ℝ) (haux:aux∈faithfulSimplex Y) {n:ℕ} (hn:0<n)
    (t:TypeClass X n) (u:TypeClass Y n)
    (hmass:1/(2*typePolynomial Y n)≤rowClassMass aux u)
    (c:ℝ) (hgap:c≤relEntropy (empirical t) r-relEntropy (empirical u) s) :
    rowClassMass r t≤2*typePolynomial Y n*Real.exp (-(n:ℝ)*c)*rowClassMass s u := by
  have hp:0<2*typePolynomial Y n:=by
    exact mul_pos (by norm_num) (typePolynomial_pos Y n)
  have hl:=type_lower_of_high_mass aux s haux hs hn u hmass
  have hd : Real.exp (-(n:ℝ)*relEntropy (empirical u) s)/(2*typePolynomial Y n)≤rowClassMass s u := by
    convert hl using 1
    ring
  have he:Real.exp (-(n:ℝ)*relEntropy (empirical u) s)≤
      rowClassMass s u*(2*typePolynomial Y n):=(div_le_iff₀ hp).mp hd
  calc
    rowClassMass r t≤Real.exp (-(n:ℝ)*relEntropy (empirical t) r):=type_upper r hr hn t
    _≤Real.exp (-(n:ℝ)*c)*Real.exp (-(n:ℝ)*relEntropy (empirical u) s):=by
      rw [←Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left hgap (show 0≤(n:ℝ) by positivity)]
    _≤Real.exp (-(n:ℝ)*c)*(rowClassMass s u*(2*typePolynomial Y n)):=
      mul_le_mul_of_nonneg_left he (Real.exp_pos _).le
    _=_:=by ring

theorem eventually_small_ratios (I X Y:Type) [Fintype I] [Fintype X]
    [Fintype Y] [DecidableEq Y] (c:ℝ) (hc:0<c) :
    ∀ᶠ n:ℕ in atTop,
      2*typePolynomial X n*typePolynomial Y n*Real.exp (-(n:ℝ)*c)≤
        tolerance I (TypeClass Y n) := by
  let C:ℝ:=512*(1+(Fintype.card I:ℝ))
  have hC:0<C:=by dsimp [C];positivity
  have tail:=eventually_poly_exp_lt (Fintype.card X+2*Fintype.card Y) hc (div_pos zero_lt_one hC)
  filter_upwards [tail] with n hn
  have hpoly : ((n:ℝ)+1)^(Fintype.card X+2*Fintype.card Y)=
      typePolynomial X n*(typePolynomial Y n)^2 := by
    unfold typePolynomial
    rw [pow_add,Nat.mul_comm 2 (Fintype.card Y),pow_mul]
  have htail : typePolynomial X n*(typePolynomial Y n)^2*Real.exp (-(n:ℝ)*c)<1/C:=by
    rw [hpoly] at hn
    simpa only [neg_mul,mul_comm c] using hn
  have ht' := (lt_div_iff₀ hC).mp htail
  have py:1≤typePolynomial Y n:=typePolynomial_ge_one Y n
  have cardY:(Fintype.card (TypeClass Y n):ℝ)≤typePolynomial Y n:=card_le_poly n
  have hD:0<128*(1+(Fintype.card I:ℝ))*(1+(Fintype.card (TypeClass Y n):ℝ)):=by positivity
  have hDle : 128*(1+(Fintype.card I:ℝ))*(1+(Fintype.card (TypeClass Y n):ℝ)) ≤
      256*(1+(Fintype.card I:ℝ))*typePolynomial Y n := by
    have hle:1+(Fintype.card (TypeClass Y n):ℝ)≤2*typePolynomial Y n:=by linarith
    have hm:=mul_le_mul_of_nonneg_left hle (show 0≤128*(1+(Fintype.card I:ℝ)) by positivity)
    nlinarith
  unfold tolerance
  apply (le_div_iff₀ hD).2
  calc
    _ ≤ (2*typePolynomial X n*typePolynomial Y n*Real.exp (-(n:ℝ)*c))*
        (256*(1+(Fintype.card I:ℝ))*typePolynomial Y n) :=
      mul_le_mul_of_nonneg_left hDle (by
        have hpx:=typePolynomial_pos X n
        have hpy:=typePolynomial_pos Y n
        positivity)
    _ = typePolynomial X n*(typePolynomial Y n)^2*Real.exp (-(n:ℝ)*c)*C:=by
      dsimp [C];ring
    _ ≤ 1 := ht'.le

end Release007.StrictRaw.FFHT
#print axioms Release007.StrictRaw.FFHT.payoff_ball_margin
#print axioms Release007.StrictRaw.FFHT.type_mass_ratio_of_gap
#print axioms Release007.StrictRaw.FFHT.eventually_small_ratios
