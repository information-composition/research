import Release007.FFHTReverse
import Release007.FFHTTypeBounds

/-! Exact simultaneous rare-type supply at all sufficiently large block lengths.
A reverse payoff has a different meaning at its apex and on its other coordinates.
The apex supplies exponentially more mass than the target. Away from the apex,
the multiplicities of entire empirical type classes cancel in the log-odds
identity, so every unwanted flow is exponentially small. A finite cover selects
one common threshold for all realized target types (not merely each fixed law).
-/
noncomputable section
open Set Finset Filter
open scoped BigOperators Topology
namespace Release007.StrictRaw.FFHT

variable {I X Y:Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y]

theorem reversePay_cont_joint (p:Table I X) (q:Table I Y) (i j:I):
    Continuous (fun z:(Y→ℝ)×(X→ℝ)=>reversePay p q i z.1 z.2 j):=by
  by_cases h:j=i
  · simp only [reversePay,if_pos h]
    exact ((relEntropy_continuous _).comp continuous_fst).sub
      ((relEntropy_continuous _).comp continuous_snd)
  · simp only [reversePay,if_neg h]
    exact ((expected_continuous _).comp continuous_snd).sub
      ((expected_continuous _).comp continuous_fst)

/-- A strict empirical reverse log-odds margin gives actual bounds on products
of type-class masses, with no density or asymptotic approximation. -/
theorem type_leakage_of_gap (p:Table I X) (q:Table I Y) (hp:Positive p) (hq:Positive q)
    (i j:I) (hji:j≠i) {n:ℕ} (hn:0<n) (x:TypeClass X n) (y:TypeClass Y n)
    {c:ℝ} (gap:c≤reversePay p q i (empirical y) (empirical x) j):
    classLaw q n i y * classLaw p n j x ≤
      Real.exp (-(n:ℝ)*c) * classLaw q n j y * classLaw p n i x:=by
  have s := type_log_ratio_linear (p i) (p j) hn x (fun a _=>hp i a) (fun a _=>hp j a)
  have t := type_log_ratio_linear (q i) (q j) hn y (fun a _=>hq i a) (fun a _=>hq j a)
  change _ = (n:ℝ)*expected (empirical x) (logRatio (p i) (p j)) at s
  change _ = (n:ℝ)*expected (empirical y) (logRatio (q i) (q j)) at t
  simp only [reversePay,if_neg hji] at gap
  have scaled := mul_le_mul_of_nonneg_left gap (Nat.cast_nonneg (α:=ℝ) n)
  rw [←classLaw_row p n i x,←classLaw_row p n j x] at s
  rw [←classLaw_row q n i y,←classLaw_row q n j y] at t
  have qI := classLaw_pos q hq n i y
  have qJ := classLaw_pos q hq n j y
  have pI := classLaw_pos p hp n i x
  have pJ := classLaw_pos p hp n j x
  calc
    _ = Real.exp (Real.log (classLaw q n i y) + Real.log (classLaw p n j x)) := by
      rw [Real.exp_add,Real.exp_log qI,Real.exp_log pJ]
    _ ≤ Real.exp (-(n:ℝ)*c + (Real.log (classLaw q n j y)+Real.log (classLaw p n i x))) := by
      apply Real.exp_le_exp.mpr;linarith only [s,t,scaled]
    _ = _ := by rw [Real.exp_add,Real.exp_add,Real.exp_log qJ,Real.exp_log pI];ring

private def Supplied (p:Table I X) (q:Table I Y) (n:ℕ) (i:I) (y:TypeClass Y n):Prop:=
  ∃x:TypeClass X n,classLaw q n i y≤tolerance I (TypeClass Y n)*classLaw p n i x ∧
    ∀j,j≠i→classLaw q n i y*classLaw p n j x≤
      tolerance I (TypeClass Y n)*classLaw q n j y*classLaw p n i x

private theorem supplied_near [Nonempty X] [Nonempty Y]
    (p:Table I X) (q:Table I Y) (hp:Positive p) (hq:Positive q)
    (np:Normalized p) (nq:Normalized q) (tests:Tests p q) (i:I)
    (v:Y→ℝ) (hv:v∈stdSimplex ℝ Y) (hne:v≠q i):
    ∃U∈𝓝 v,∀ᶠ n:ℕ in atTop,∀v'∈U,∀ y:TypeClass Y n,empirical y=v'→Supplied p q n i y:=by
  letI : Nonempty I:=⟨i⟩
  obtain ⟨u,hu,strict⟩:=reverse_strict p q hp hq np nq tests i v hv hne
  obtain ⟨c,hc,r,hr,margin⟩:=payoff_ball_margin (reversePay p q i)
    (reversePay_cont_joint p q i) v u strict
  refine ⟨Metric.ball v r,Metric.ball_mem_nhds v hr,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ),eventually_high_mass_type u hu r hr,
    eventually_small_ratios I X Y c hc] with n hn typical tiny
  intro v' hv' y ey
  obtain ⟨x,hx,mass⟩:=typical
  have dy:dist (empirical y) v<r:=by rw [ey];exact hv'
  have hpair := margin (empirical y) (empirical x) dy hx
  have pos := (Real.exp_pos (-(n:ℝ)*c)).le
  have P:=typePolynomial_ge_one X n
  have Q:=typePolynomial_ge_one Y n
  have p2:0≤2*typePolynomial X n:=by linarith
  have near:2*typePolynomial X n*Real.exp (-(n:ℝ)*c)≤tolerance I (TypeClass Y n):=by
    refine le_trans ?_ tiny
    apply mul_le_mul_of_nonneg_right _ pos
    simpa using (mul_le_mul_of_nonneg_left Q p2)
  have leak:Real.exp (-(n:ℝ)*c)≤tolerance I (TypeClass Y n):=by
    refine le_trans ?_ near
    simpa using (mul_le_mul_of_nonneg_right (show (1:ℝ)≤2*typePolynomial X n by linarith) pos)
  refine ⟨x,?_,?_⟩
  · have H:=type_mass_ratio_of_gap (q i) (p i) (hq i) (hp i) u hu hn y x mass.le c
        (by simpa only [reversePay,if_pos rfl] using hpair i)
    simp only [classLaw_row]
    exact H.trans (mul_le_mul_of_nonneg_right near (rowClassMass_nonneg (fun a=>(hp i a).le) x))
  · intro j hj
    refine (type_leakage_of_gap p q hp hq i j hj hn x y (hpair j)).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right leak (classLaw_pos q hq n j y).le)
      (classLaw_pos p hp n i x).le

/-- Every rare target type gets a real supplier type, simultaneously at all
sufficiently large block lengths, with enough mass and uniformly small crosstalk. -/
theorem eventually_supply [Nonempty X] [Nonempty Y]
    (p:Table I X) (q:Table I Y) (hp:Positive p) (hq:Positive q)
    (np:Normalized p) (nq:Normalized q) (tests:Tests p q) (ry:ℝ) (hry:0<ry):
    ∀ᶠ n:ℕ in atTop,∀i:I,∀y:TypeClass Y n,ry≤dist (empirical y) (q i)→
      ∃x:TypeClass X n,classLaw q n i y≤tolerance I (TypeClass Y n)*classLaw p n i x ∧
        ∀j,j≠i→classLaw q n i y*classLaw p n j x≤
          tolerance I (TypeClass Y n)*classLaw q n j y*classLaw p n i x:=by
  classical
  apply Filter.eventually_all.mpr;intro i
  let K:Set (Y→ℝ):=stdSimplex ℝ Y ∩ {v|ry≤dist v (q i)}
  have hK:IsCompact K:=(isCompact_stdSimplex Y).inter_right <|
    isClosed_le continuous_const (continuous_id.dist continuous_const)
  have near:∀v∈K,∃U∈𝓝 v,∀ᶠ n:ℕ in atTop,∀v'∈U,∀y:TypeClass Y n,empirical y=v'→Supplied p q n i y:=by
    intro v hv
    have hd:ry≤dist v (q i):=hv.2
    apply supplied_near p q hp hq np nq tests i v hv.1
    intro eq;rw [eq,dist_self] at hd;linarith
  have unif:=compact_eventually K hK atTop (fun (n:ℕ) v=>∀y:TypeClass Y n,empirical y=v→Supplied p q n i y) near
  filter_upwards [eventually_gt_atTop (0:ℕ),unif] with n hn all
  intro y hy
  exact all (empirical y) ⟨empirical_simplex hn y,hy⟩ y rfl

#print axioms type_leakage_of_gap
#print axioms eventually_supply
end Release007.StrictRaw.FFHT