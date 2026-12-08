import Release007.HarmonicRawReduction
/-! # Gluing a true positive residual catalyst behind an actual partial converter -/
noncomputable section
open scoped BigOperators
namespace Release007.Graded.Peel
open StrictRaw
variable {I X Y F:Type} [Fintype X] [Fintype Y] [Fintype F] {p:Table I X} {q:Table I Y}

abbrev Unused (D:Peel p q):={x:X//D.frac x<1}
abbrev Unfilled (D:Peel p q):={y:Y//D.filled y=false}
def leftoverSource (D:Peel p q):Table I D.Unused:=fun i x=>(1-D.frac x.val)*p i x.val
def leftoverTarget (D:Peel p q):Table I D.Unfilled:=fun i y=>q i y.val
theorem leftover_source_pos (D:Peel p q) (hp:Positive p):Positive D.leftoverSource:=
  fun i x=>mul_pos (sub_pos.mpr x.property) (hp i _)
theorem leftover_target_pos (D:Peel p q) (hq:Positive q):Positive D.leftoverTarget:=fun i y=>hq i _
theorem residual_strict_score [Fintype I] [DecidableEq I] (D:Peel p q) (hp:Positive p) (h:D.Strict β)
    (hz:∑i,β i=0) : ∀y:D.Unfilled,∃x:D.Unused,score β D.leftoverTarget y<score β D.leftoverSource x:=by
  intro y
  obtain ⟨x,hx,he⟩:=h.2 y.val y.property
  refine ⟨⟨x,hx⟩,?_⟩
  change score β q y.val < ∑i,β i*Real.log ((1-D.frac x)*p i x)
  simp only [Real.log_mul (sub_pos.mpr hx).ne' (hp _ _).ne',mul_add,Finset.sum_add_distrib,←Finset.sum_mul,hz,zero_mul,zero_add]
  exact he

def extra (D:Peel p q) (L:(D.Unused×F)→(D.Unfilled×F)→ℝ) (z:X×F) (w:Y×F):ℝ:=
  if h:D.frac z.1<1 ∧ D.filled w.1=false then (1-D.frac z.1)*L (⟨z.1,h.1⟩,z.2) (⟨w.1,h.2⟩,w.2) else 0
def kept [DecidableEq F] (D:Peel p q) (z:X×F) (w:Y×F):ℝ:=if z.2=w.2 then D.K z.1 w.1 else 0

theorem kept_cap [DecidableEq F] (D:Peel p q) (z:X×F):∑w:Y×F,D.kept z w≤D.frac z.1:=by
  simpa [kept,Fintype.sum_prod_type] using D.budget z.1

theorem kept_exact [DecidableEq F] (D:Peel p q) (R:Table I F) (i:I) (w:Y×F):
    (∑z,product p R i z*D.kept z w)=(if D.filled w.1 then q i w.1 else 0)*R i w.2:=by
  rw [Fintype.sum_prod_type,←D.exact_col,Finset.sum_mul]
  apply Finset.sum_congr rfl;intro x _
  simp [kept,product,mul_ite,mul_right_comm]

theorem extra_cap (D:Peel p q) (L:(D.Unused×F)→(D.Unfilled×F)→ℝ) (hc:Substochastic L)
    (z:X×F):∑w:Y×F,D.extra L z w ≤ 1-D.frac z.1:=by
  classical
  rw [Fintype.sum_prod_type]
  by_cases hx:D.frac z.1<1
  · rw [←Harmonic.sum_supported_subtype (fun y=>D.filled y=false) (fun y=>∑f,D.extra L z (y,f))
      (fun y hy=>by simp [extra,hy])]
    have eq:(∑y:D.Unfilled,∑f,D.extra L z (y.val,f))=(1-D.frac z.1)*∑w,L (⟨z.1,hx⟩,z.2) w:=by
      rw [Fintype.sum_prod_type,Finset.mul_sum]
      apply Finset.sum_congr rfl;intro y _;simp [extra,hx,y.property,Finset.mul_sum]
    rw [eq]
    exact (mul_le_mul_of_nonneg_left (hc.2 _) (sub_nonneg.mpr (D.frac_le_one _))).trans_eq (mul_one _)
  · simp [extra,hx,D.frac_le_one]

theorem extra_rows (D:Peel p q) (R:Table I F) (L:(D.Unused×F)→(D.Unfilled×F)→ℝ)
    (he:Converts (product D.leftoverSource R) (product D.leftoverTarget R) L) (i:I) (w:Y×F):
    (∑z,product p R i z*D.extra L z w)=if D.filled w.1=false then q i w.1*R i w.2 else 0:=by
  classical
  by_cases hy:D.filled w.1=false
  · rw [if_pos hy,Fintype.sum_prod_type]
    rw [←Harmonic.sum_supported_subtype (fun x=>D.frac x<1) (fun x=>∑f,product p R i (x,f)*D.extra L (x,f) w)
      (fun x hx=>by simp [extra,hx])]
    have h:=he i (⟨w.1,hy⟩,w.2)
    rw [Fintype.sum_prod_type] at h
    apply Eq.trans _ h
    apply Finset.sum_congr rfl;intro x _
    apply Finset.sum_congr rfl;intro f _
    simp only [extra,hy,x.property,and_self,dif_pos,product,leftoverSource]
    ring
  · simp [extra,hy]

/-- Fractions are real, the target is filled columnwise, and the same residual helper is returned
on the untouched branch. Equal mass forces genuine TP for the assembled map. -/
theorem restore_witness [Fintype I] [DecidableEq I] [Nonempty I] (D:Peel p q) (hp:Positive p)
    (h:FaithfulReplacement D.leftoverSource D.leftoverTarget) : FaithfulReplacement p q:=by
  classical
  obtain ⟨n,hn,R,L,hl,hR,hs⟩:=h
  let K z w:=D.kept z w+D.extra L z w
  have cap:Substochastic K:=by
    constructor
    · intro z w
      have a:0≤D.kept z w:=by unfold kept;split <;> first | apply D.nonneg | exact le_rfl
      have b:0≤D.extra L z w:=by unfold extra;split <;> first | exact mul_nonneg (sub_nonneg.mpr (D.frac_le_one _)) (hl.capacity.1 _ _) | exact le_rfl
      exact add_nonneg a b
    · intro z;change ∑w,(D.kept z w+D.extra L z w)≤1
      rw [Finset.sum_add_distrib];linarith [D.kept_cap z,D.extra_cap L hl.capacity z]
  have he:Converts (product p R) (product q R) K:=by
    intro i w
    change ∑z,product p R i z*(D.kept z w+D.extra L z w)=_
    simp only [mul_add,Finset.sum_add_distrib,D.kept_exact R i w,D.extra_rows R L hl.exactReturn i w]
    cases e:D.filled w.1 <;> simp [e,product]
  refine ⟨n,hn,R,K,⟨hl.nonneg,hl.normalized,cap,he⟩,hR,?_⟩
  intro eq
  obtain ⟨i⟩:=‹Nonempty I›
  apply stochastic_of_mass_eq cap he i (fun z=>mul_pos (hp _ _) (hR _ _))
  change mass (product p R) i=mass (product q R) i
  rw [StrictRaw.mass_product,StrictRaw.mass_product];exact congrArg (·*mass R i) (eq i)

/-- The peeled fractions may be arbitrary. The residual hypotheses below must concern the *same*
actual residual tables at every order/direction; individual directionwise peels do not get this for free. -/
theorem restore_strict_raw [Fintype I] [DecidableEq I] [Nonempty I] (ffht:NormalizedComparison I) (D:Peel p q)
    [Nonempty D.Unused] [Nonempty D.Unfilled] (hp:Positive p) (hq:Positive q)
    (hm:∀i,mass D.leftoverTarget i<mass D.leftoverSource i)
    (he:ExteriorMoments D.leftoverSource D.leftoverTarget) (ht:Tropical D.leftoverSource D.leftoverTarget) :
    FaithfulReplacement p q:=
  D.restore_witness hp (raw_of_normalized ffht _ _ (D.leftover_source_pos hp) (D.leftover_target_pos hq) hm he ht)

end Release007.Graded.Peel
#print axioms Release007.Graded.Peel.restore_witness

