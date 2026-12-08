import Release007.InductionFFHTData
/-! Actual common typical balls for every ordered pair, assuming only strict
ordered KL tests. Target distributions may coincide. A single positive
KL gap controls the cross-label source load even on rare target types. -/
noncomputable section
open scoped BigOperators
namespace Release007.StrictRaw.FFHT
variable {I X Y:Type} [Fintype I] [Fintype X] [Fintype Y] [DecidableEq I]
def contrast (p:Table I X) (i k:I) (u:X→ℝ):ℝ:=∑x,u x*(Real.log (p i x)-Real.log (p k x))
theorem source_contrast (p:Table I X) (k i:I):contrast p i k (p k)= -kl p k i:=by
  unfold contrast kl;rw [←Finset.sum_neg_distrib];apply Finset.sum_congr rfl;intro x _;ring

theorem classical_kl_nonneg (q:Table I Y) (hq:Positive q) (nq:Normalized q) (i k:I):0≤kl q i k:=by
  have localBound (y:Y):q i y-q k y≤q i y*(Real.log (q i y)-Real.log (q k y)):=by
    have b:=Real.log_le_sub_one_of_pos (div_pos (hq k y) (hq i y))
    rw [Real.log_div (hq k y).ne' (hq i y).ne'] at b
    have z:=mul_le_mul_of_nonneg_right b (hq i y).le
    simp only [sub_mul,div_mul_cancel₀ _ (hq i y).ne',one_mul] at z;linarith only [z]
  have z:=Finset.sum_le_sum (s:=Finset.univ) (fun y _=>localBound y)
  rw [Finset.sum_sub_distrib,nq i,nq k,sub_self] at z;exact z

def readingSize (p:Table I X) (i k:I):ℝ:=∑x,|Real.log (p i x)-Real.log (p k x)|
theorem reading_nn (p:Table I X) (i k:I):0≤readingSize p i k:=Finset.sum_nonneg (fun _ _=>abs_nonneg _)
theorem contrast_lip (p:Table I X) (i k:I) (u v:X→ℝ):
    |contrast p i k u-contrast p i k v|≤dist u v*readingSize p i k:=by
  unfold contrast readingSize;rw [←Finset.sum_sub_distrib,Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum;intro x _
  rw [←sub_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right (by simpa only [Real.dist_eq] using dist_le_pi_dist u v x) (abs_nonneg _)

structure TypicalWidth (p:Table I X) (q:Table I Y) where
  r:ℝ
  g:ℝ
  rp:0<r
  gp:0<g
  apart:∀k i:I,k≠i→2*r<dist (p k) (p i)
  cross:∀i k:I,i≠k→∀u v,dist u (p k)<r→dist v (q k)<r→contrast p i k u+contrast q k i v≤ -g

theorem choose_width [Nonempty I] (p:Table I X) (q:Table I Y) (hq:Positive q) (nq:Normalized q)
    (strict:∀i k:I,i≠k→kl q i k<kl p i k):Nonempty (TypicalWidth p q):=by
  classical
  have distinct(i k:I)(ne:i≠k):p i≠p k:=by
    intro e
    have zero:kl p i k=0:=by simp [kl,congrFun e]
    linarith only [zero,strict i k ne,classical_kl_nonneg q hq nq i k]
  let gap(j:I×I):ℝ:=if j.1=j.2 then 1 else min (dist (p j.1) (p j.2)) (kl p j.1 j.2-kl q j.1 j.2)
  have pos(j:I×I):0<gap j:=by
    dsimp only [gap];split_ifs with e
    · norm_num
    · exact lt_min (dist_pos.mpr (distinct _ _ e)) (sub_pos.mpr (strict _ _ e))
  obtain ⟨j,_,mn⟩:=Finset.exists_min_image Finset.univ gap Finset.univ_nonempty
  let m:=gap j
  have hm:0<m:=pos j
  let A(i:I×I):=readingSize p i.1 i.2+readingSize q i.2 i.1
  let C:=1+∑z:I×I,A z
  have Ann(k:I×I):0≤A k:=add_nonneg (reading_nn ..) (reading_nn ..)
  have Cpos:0<C:=by dsimp only [C];linarith only [Finset.sum_nonneg (s:=Finset.univ) (fun k _=>Ann k)]
  have Amax(i k:I):A (i,k)≤C:=by
    dsimp only [C];linarith only [Finset.single_le_sum (f:=A) (fun z _=>Ann z) (Finset.mem_univ (i,k))]
  let r:=min (m/4) (m/(4*C))
  have rp:0<r:=lt_min (by positivity) (by positivity)
  refine ⟨⟨r,m/2,rp,half_pos hm,?_,?_⟩⟩
  · intro i k ne
    have b:m≤gap (i,k):=mn _ (Finset.mem_univ _)
    simp only [gap,ne,if_false] at b
    have r1:r≤m/4:=min_le_left _ _
    linarith only [b.trans (min_le_left _ _),r1,hm]
  · intro i k ne u v pu qv
    have b:m≤gap (k,i):=mn _ (Finset.mem_univ _)
    simp only [gap,Ne.symm ne,if_false] at b
    have k1:contrast p i k u-contrast p i k (p k)≤r*readingSize p i k:=
      ((le_abs_self _).trans (contrast_lip _ _ _ _ _)).trans (mul_le_mul_of_nonneg_right pu.le (reading_nn ..))
    have k2:contrast q k i v-contrast q k i (q k)≤r*readingSize q k i:=
      ((le_abs_self _).trans (contrast_lip _ _ _ _ _)).trans (mul_le_mul_of_nonneg_right qv.le (reading_nn ..))
    rw [source_contrast] at k1
    have eq:contrast q k i (q k)=kl q k i:=rfl
    rw [eq] at k2
    have bound:r*(4*C)≤m:=(le_div_iff₀ (by positivity:0<4*C)).1 (min_le_right _ _)
    have rm:=mul_le_mul_of_nonneg_left (Amax i k) rp.le
    dsimp only [A] at rm
    nlinarith only [k1,k2,rm,b.trans (min_le_right _ _),bound,hm]
end Release007.StrictRaw.FFHT
#print axioms Release007.StrictRaw.FFHT.choose_width