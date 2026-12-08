import Release007.FFHTForward

/-! Strict reverse supply margin for each hidden-state index, including the
zero-price tropical boundary of the finite-coordinate minimax. All optimized
source witnesses are faithful, so a later typicality argument needs no rounding
at zero coordinates. -/
noncomputable section
open Set Finset
open scoped BigOperators Pointwise
namespace Release007.StrictRaw.FFHT
open Harmonic

variable {I X Y : Type} [Fintype I] [DecidableEq I] [Fintype X] [Fintype Y]

def logRatio (r s : X→ℝ) (x : X) : ℝ := Real.log (r x)-Real.log (s x)

def reversePay (p : Table I X) (q : Table I Y) (i : I) (v : Y→ℝ) (u : X→ℝ) (j : I) : ℝ :=
  if j=i then relEntropy v (q i)-relEntropy u (p i)
  else expected u (logRatio (p i) (p j)) - expected v (logRatio (q i) (q j))

theorem reversePay_cont_left (p : Table I X) (q : Table I Y) (i : I) (u : X→ℝ) (j : I) :
    Continuous (fun v : Y→ℝ => reversePay p q i v u j) := by
  by_cases h : j=i
  · simp only [reversePay,if_pos h]
    exact (relEntropy_continuous (q i)).sub continuous_const
  · simp only [reversePay,if_neg h]
    exact continuous_const.sub (expected_continuous (logRatio (q i) (q j)))

theorem reversePay_cont_right (p : Table I X) (q : Table I Y) (i : I) (v : Y→ℝ) (j : I) :
    Continuous (fun u : X→ℝ => reversePay p q i v u j) := by
  by_cases h : j=i
  · simp only [reversePay,if_pos h]
    exact continuous_const.sub (relEntropy_continuous (p i))
  · simp only [reversePay,if_neg h]
    exact (expected_continuous (logRatio (p i) (p j))).sub continuous_const

theorem reversePay_concave (p : Table I X) (q : Table I Y) (i : I) (v : Y→ℝ) (j : I) :
    ConcaveOn ℝ (faithfulSimplex X) (fun u => reversePay p q i v u j) := by
  refine ⟨faithfulSimplex_convex X,?_⟩
  intro u hu w hw a b ha hb hab
  by_cases h : j=i
  · simp only [reversePay,if_pos h,smul_eq_mul]
    have H := (relEntropy_convex (p i)).2 hu.1 hw.1 ha hb hab
    change relEntropy (a • u+b • w) (p i)≤
      a*relEntropy u (p i)+b*relEntropy w (p i) at H
    have hc : a*relEntropy v (q i)+b*relEntropy v (q i)=relEntropy v (q i) := by
      rw [←add_mul,hab,one_mul]
    linarith
  · simp only [reversePay,if_neg h,smul_eq_mul,expected_combine]
    have hc : a*expected v (logRatio (q i) (q j))+b*expected v (logRatio (q i) (q j)) =
        expected v (logRatio (q i) (q j)) := by rw [←add_mul,hab,one_mul]
    linarith

private theorem sum_without_apex (w : I→ℝ) (hw : w∈stdSimplex ℝ I) (i : I) :
    (∑ j, if j=i then 0 else w j)=1-w i := by
  have he (j : I) : w j=(if j=i then w i else 0)+(if j=i then 0 else w j) := by
    by_cases h:j=i <;> simp [h]
  have hs : (∑ j,w j)=w i+∑ j,if j=i then 0 else w j := by
    calc
      (∑ j,w j) = ∑ j,((if j=i then w i else 0)+(if j=i then 0 else w j)) :=
        Finset.sum_congr rfl fun j _=>he j
      _ = _ := by rw [Finset.sum_add_distrib]; simp
  linarith [hw.2]

private theorem apex_le_one (w : I→ℝ) (hw : w∈stdSimplex ℝ I) (i : I) : w i≤1 := by
  have h : w i≤∑ j,w j := Finset.single_le_sum (fun j _=>hw.1 j) (Finset.mem_univ i)
  rwa [hw.2] at h

private theorem vertex_of_one (w : I→ℝ) (hw : w∈stdSimplex ℝ I) (i : I) (hi:w i=1) :
    w=Analytic.vertex i := by
  classical
  funext j
  by_cases h:j=i
  · subst j;simp [Analytic.vertex,hi]
  · have hnn (k:I) : 0≤(if k=i then 0 else w k) := by
      by_cases e:k=i
      · simp [e]
      · simpa [e] using hw.1 k
    have hle : (if j=i then 0 else w j)≤∑ k,(if k=i then 0 else w k) :=
      Finset.single_le_sum (fun k _=>hnn k) (Finset.mem_univ j)
    rw [sum_without_apex w hw i,hi,sub_self] at hle
    simp only [if_neg h] at hle
    simp [Analytic.vertex,h,le_antisymm hle (hw.1 j)]

private theorem positive_ray_weights (w:I→ℝ) (hw:w∈stdSimplex ℝ I) (i:I)
    (hi:0<w i) (hr:0<1-w i) :
    ∃ D:ExteriorData I, ∃ t>0,
      (∑ j,ray D t j)=1 ∧ ∀ j,w i*ray D t j=if j=i then 1 else -w j := by
  classical
  let z : I→ℝ := fun j=>(if j=i then 0 else w j)/(1-w i)
  have hz0 : ∀j,0≤z j := by
    intro j
    dsimp [z]
    exact div_nonneg (by by_cases h:j=i <;> simp [h,hw.1 j]) hr.le
  have hzs : ∑ j,z j=1 := by
    have he : (∑ j,z j) = (1-w i)/(1-w i) := by
      simp only [z,div_eq_mul_inv,←Finset.sum_mul,sum_without_apex w hw i]
    rw [he]
    exact div_self hr.ne'
  have hzi : z i=0 := by simp [z]
  let D : ExteriorData I := ⟨i,z,hz0,hzs,hzi⟩
  let t : ℝ := (1-w i)/w i
  have ht:0<t := div_pos hr hi
  have hscaled : ∀j,w i*ray D t j=if j=i then 1 else -w j := by
    intro j
    by_cases hj:j=i
    · subst j
      simp only [ray,Analytic.vertex,ExteriorLayout.spike,D,Pi.add_apply,Pi.smul_apply,
        smul_eq_mul,Pi.sub_apply,if_true,hzi,sub_zero,mul_one]
      dsimp [t]
      field_simp [hi.ne']
      ring
    · simp only [ray,Analytic.vertex,ExteriorLayout.spike,D,Pi.add_apply,Pi.smul_apply,
        smul_eq_mul,Pi.sub_apply,if_neg hj,zero_add,zero_sub,z]
      dsimp [t]
      field_simp [hi.ne',hr.ne']
  refine ⟨D,t,ht,?_,hscaled⟩
  have he : (∑ j,w i*ray D t j)=w i:=by
    simp_rw [hscaled]
    have hpoint (j:I) : (if j=i then (1:ℝ) else -w j)=
        (if j=i then 1 else 0)-(if j=i then 0 else w j) := by
      by_cases h:j=i <;> simp [h]
    simp_rw [hpoint,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true,
      sum_without_apex w hw i]
    ring
  rw [←Finset.mul_sum] at he
  exact (mul_left_cancel₀ hi.ne' (by simpa only [mul_one] using he))

private theorem reverse_sum (p : Table I X) (q : Table I Y) (i:I) (u:X→ℝ) (v:Y→ℝ)
    (w:I→ℝ) (hw:w∈stdSimplex ℝ I) :
    (∑ j,w j*reversePay p q i v u j)=
      relEntropy v (q i)-relEntropy u (p i) +
        (∑ j,if j=i then 0 else w j*(relEntropy u (p j)-relEntropy v (q j))) := by
  have hpoint (j:I) : w j*reversePay p q i v u j =
      (if j=i then 0 else w j*(relEntropy u (p j)-relEntropy v (q j)))+
      w j*(relEntropy v (q i)-relEntropy u (p i)) := by
    by_cases h:j=i
    · subst j;simp [reversePay]
    · simp only [reversePay,if_neg h]
      change w j*(expected u (fun x=>Real.log (p i x)-Real.log (p j x)) -
        expected v (fun y=>Real.log (q i y)-Real.log (q j y))) = _
      rw [←relEntropy_diff u (p i) (p j),←relEntropy_diff v (q i) (q j)]
      ring
  simp_rw [hpoint,Finset.sum_add_distrib,←Finset.sum_mul,hw.2,one_mul]
  ring

private theorem reverse_weighted_ray (p:Table I X) (q:Table I Y) (i:I) (u:X→ℝ) (v:Y→ℝ)
    (w a:I→ℝ) (hw:w∈stdSimplex ℝ I)
    (hscaled:∀j,w i*a j=if j=i then 1 else -w j) :
    (∑ j,w j*reversePay p q i v u j)=w i*((∑ j,a j*relEntropy v (q j))-
      ∑ j,a j*relEntropy u (p j)) := by
  rw [reverse_sum p q i u v w hw]
  have he : w i*((∑ j,a j*relEntropy v (q j))-
      ∑ j,a j*relEntropy u (p j)) =
        ∑ j,(w i*a j)*(relEntropy v (q j)-relEntropy u (p j)) := by
    simp only [mul_sub,Finset.mul_sum,Finset.sum_sub_distrib,mul_assoc]
  rw [he]
  have hpoint (j:I) : (w i*a j)*(relEntropy v (q j)-relEntropy u (p j))=
      (if j=i then relEntropy v (q i)-relEntropy u (p i) else 0)+
      (if j=i then 0 else w j*(relEntropy u (p j)-relEntropy v (q j))) := by
    rw [hscaled]
    by_cases h:j=i
    · subst j;simp
    · simp [h];ring
  simp_rw [hpoint,Finset.sum_add_distrib,Finset.sum_ite_eq',
    Finset.mem_univ,if_true]

private theorem expected_lt_of_all_lt {A:Type} [Fintype A]
    (v f:A→ℝ) (hv:v∈stdSimplex ℝ A) {c:ℝ} (h:∀x,f x<c) :
    expected v f<c := by
  classical
  have hx : ∃ x,0<v x := by
    by_contra hnone
    have hz (x:A):v x=0:=le_antisymm (le_of_not_gt (fun h=>hnone ⟨x,h⟩)) (hv.1 x)
    simpa [hz] using hv.2
  obtain ⟨x,hx⟩:=hx
  have H := Finset.sum_lt_sum (s:=(univ:Finset A))
    (fun y _=>mul_le_mul_of_nonneg_left (h y).le (hv.1 y))
    ⟨x,Finset.mem_univ _,mul_lt_mul_of_pos_left (h x) hx⟩
  unfold expected
  rw [←Finset.sum_mul,hv.2,one_mul] at H
  exact H

private theorem faithful_expect_gt {A:Type} [Fintype A] [DecidableEq A]
    (r f:A→ℝ) (hr:r∈faithfulSimplex A) (x:A) (c:ℝ) (h:c<f x) :
    ∃ u∈faithfulSimplex A,c<expected u f := by
  let g : ℝ := f x-c
  let d : ℝ := 2*(g+|expected r f-f x|+1)
  have hg : 0<g:=sub_pos.mpr h
  have hd : 0<d:=by dsimp [d];positivity
  let e : ℝ := g/d
  have he : 0<e:=div_pos hg hd
  have he1 : e<1:=by
    apply (div_lt_iff₀ hd).2
    dsimp [d]
    linarith [abs_nonneg (expected r f-f x)]
  let u : A→ℝ := (1-e) • Analytic.vertex x + e • r
  have hu : u∈faithfulSimplex A := by
    refine ⟨convex_stdSimplex ℝ A (vertex_simplex x) hr.1 (by linarith) he.le (by ring),?_⟩
    intro y
    change 0<(1-e)*Analytic.vertex x y+e*r y
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (by linarith) ((vertex_simplex x).1 y)) (mul_pos he (hr.2 y))
  refine ⟨u,hu,?_⟩
  change c<expected ((1-e) • Analytic.vertex x+e • r) f
  rw [expected_combine,vertex_expect]
  have hdabs : |expected r f-f x|<d := by
    dsimp [d];linarith [abs_nonneg (expected r f-f x)]
  have hm := mul_lt_mul_of_pos_left hdabs he
  have heg : e*d=g := by dsimp [e];field_simp [hd.ne']
  rw [heg] at hm
  have hlow := mul_le_mul_of_nonneg_left (neg_abs_le (expected r f-f x)) he.le
  dsimp [g] at hm
  nlinarith

private theorem weighted_expected {A:Type} [Fintype A] (u:A→ℝ) (w:I→ℝ) (f:I→A→ℝ) :
    (∑ j,w j*expected u (f j))=expected u (fun x=>∑ j,w j*f j x) := by
  simp only [expected,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem score_exterior_eq {A:Type} [Fintype A] (p:Table I A) (i:I) (w:I→ℝ)
    (hw:w∈stdSimplex ℝ I) (x:A) :
    Graded.score (ExteriorLayout.spike i 1-w) p x =
      ∑ j,w j*logRatio (p i) (p j) x := by
  simp only [Graded.score,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib,
    ExteriorLayout.sum_spike,one_mul,logRatio,mul_sub,←Finset.sum_mul,hw.2]

private theorem tropical_weighted_positive [Nonempty X] (p:Table I X) (q:Table I Y)
    (hp:Positive p) (np:Normalized p) (tests:Tropical p q)
    (i:I) (v:Y→ℝ) (hv:v∈stdSimplex ℝ Y) (w:I→ℝ) (hw:w∈stdSimplex ℝ I)
    (hi:w i=0) :
    ∃ u∈faithfulSimplex X,0<∑ j,w j*reversePay p q i v u j := by
  classical
  let β:I→ℝ:=ExteriorLayout.spike i 1-w
  have hβ : β∈exteriorDirections I := by
    apply Set.mem_iUnion.2
    exact ⟨i,⟨w,⟨hw,hi⟩,rfl⟩⟩
  obtain ⟨x0,_,hmax⟩:=Finset.exists_max_image (univ:Finset X) (Graded.score β p) Finset.univ_nonempty
  have hall (y:Y) : Graded.score β q y<Graded.score β p x0 := by
    obtain ⟨x,hx⟩:=tests β hβ y
    exact hx.trans_le (hmax x (Finset.mem_univ _))
  have ht:=expected_lt_of_all_lt v (Graded.score β q) hv hall
  obtain ⟨u,hu,hU⟩:=faithful_expect_gt (p i) (Graded.score β p) (faithful_row p hp np i) x0
    (expected v (Graded.score β q)) ht
  refine ⟨u,hu,?_⟩
  have hpoint (j:I) : w j*reversePay p q i v u j=
      w j*(expected u (logRatio (p i) (p j))-expected v (logRatio (q i) (q j))) := by
    by_cases h:j=i
    · subst j;simp [hi]
    · simp [reversePay,h]
  simp_rw [hpoint,mul_sub,Finset.sum_sub_distrib,weighted_expected]
  -- The zero-price case is the actual normalized exterior direction.
  simp_rw [←score_exterior_eq p i w hw,←score_exterior_eq q i w hw]
  exact sub_pos.mpr hU

/-- The strictly positive reverse payoffs simultaneously supply one
target atypical column in its own state and suppress every wrong state. -/
theorem reverse_strict [Nonempty X] [Nonempty Y]
    (p:Table I X) (q:Table I Y) (hp:Positive p) (hq:Positive q)
    (np:Normalized p) (nq:Normalized q) (tests:Tests p q)
    (i:I) (v:Y→ℝ) (hv:v∈stdSimplex ℝ Y) (hne:v≠q i) :
    ∃ u∈faithfulSimplex X,∀j,0<reversePay p q i v u j := by
  classical
  apply strict_feasible_of_weighted (faithfulSimplex X) ⟨p i,faithful_row p hp np i⟩
    _ (reversePay_concave p q i v)
  intro w hw
  by_cases h0 : w i=0
  · exact tropical_weighted_positive p q hp np tests.tropical i v hv w hw h0
  have hi : 0<w i:=lt_of_le_of_ne (hw.1 i) (Ne.symm h0)
  by_cases h1 : w i=1
  · have hvw:=vertex_of_one w hw i h1
    subst w
    refine ⟨p i,faithful_row p hp np i,?_⟩
    simp only [Analytic.vertex,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',
      Finset.mem_univ,if_true,reversePay,relEntropy_self,sub_zero]
    exact relEntropy_pos hv (faithful_row q hq nq i).1 (hq i) hne
  have hr : 0<1-w i:=sub_pos.mpr (lt_of_le_of_ne (apex_le_one w hw i) h1)
  obtain ⟨D,t,ht,ha,hscaled⟩:=positive_ray_weights w hw i hi hr
  let a := ray D t
  let u := gibbs p a
  refine ⟨u,⟨gibbs_simplex p a,gibbs_pos p a⟩,?_⟩
  rw [reverse_weighted_ray p q i u v w a hw hscaled,
    weighted_relEntropy q a ha v hv,
    weighted_relEntropy p a ha u (gibbs_simplex p a)]
  change 0<w i*(relEntropy v (gibbs q a)-Real.log (partitionFunction q a)-
    (relEntropy (gibbs p a) (gibbs p a)-Real.log (partitionFunction p a)))
  rw [relEntropy_self]
  have hZ : partitionFunction q a<partitionFunction p a:=by
    rw [partition_eq_moment,partition_eq_moment]
    exact tests.exterior D t ht
  have hl:=Real.log_lt_log (partition_pos q a) hZ
  have hk:=relEntropy_nonneg hv (gibbs_simplex q a) (gibbs_pos q a)
  exact mul_pos hi (by linarith)

end Release007.StrictRaw.FFHT
#print axioms Release007.StrictRaw.FFHT.reverse_strict
