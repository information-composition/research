import Release007.InductionRareBudget
/-! Evaluation and uniform perturbation of the actual bulk sums in the two
physical families of Cartesian occurrences, rather than a postulated bound
on a signed gap. -/
noncomputable section
namespace Release007.Graded.RareBounds
open StrictRaw Harmonic
open scoped BigOperators
set_option maxHeartbeats 850000
attribute [local instance] Classical.propDecidable
variable {I X C G:Type} [Fintype I] [DecidableEq I] [Fintype X] [Fintype C] [AddCommGroup G] [DecidableEq G]

def bulk (p:Table I X) (a:X→G) (d:C→G) (z:G) (f:C→ℝ) (α:I→ℝ):ℝ:=
  ∑u:Occ a d z,Real.exp (score α p u.1.1)*f u.1.2

theorem bulk_nn (p:Table I X) (a:X→G) (d:C→G) (z:G) (f:C→ℝ) (hf:∀c,0≤f c) (α:I→ℝ):
    0≤bulk p a d z f α:=Finset.sum_nonneg (fun u _=>mul_nonneg (Real.exp_pos _).le (hf u.1.2))

theorem atom_bound (p:Table I X):
    ∃K:ℝ,0≤K ∧ ∀(D:ExteriorData I) t,t≥1→∀x,Real.exp (score (ray D t) p x)≤Real.exp (t*K):=by
  obtain ⟨C,hC,h⟩:=finite_upper (fun z:I×X=>Real.log (p z.1 z.2))
  refine ⟨3*C,by linarith,?_⟩
  intro D t ht x
  have hd:=ray_abs_dot D t (le_trans zero_le_one ht) (fun i=>Real.log (p i x)) (fun i=>h (i,x))
  apply Real.exp_le_exp.mpr
  change dot (ray D t) (fun i=>Real.log (p i x))≤_
  apply (le_abs_self _).trans (hd.trans ?_)
  nlinarith [mul_nonneg (sub_nonneg.mpr ht) hC]

theorem bulk_envelope (p:Table I X) (a:X→G) (d:C→G) (F:ExteriorData I→ℝ→C→ℝ)
    (K:ℝ) (hk:0≤K) (h:∀D t,t≥1→∀c,0≤F D t c ∧ F D t c≤K*Real.exp (t*K)):
    ∃L:ℝ,0<L ∧ ∀(D:ExteriorData I) t,t≥1→∀z,0≤bulk p a d z (F D t) (ray D t) ∧
       bulk p a d z (F D t) (ray D t) ≤ L*Real.exp (t*L):=by
  classical
  obtain ⟨U,hU,amp⟩:=atom_bound p
  let N:ℝ:=Fintype.card (X×C)
  let L:=1+N*K+U+K
  have hN:0≤N:=Nat.cast_nonneg _
  have hL:0<L:=by unfold L;positivity
  refine ⟨L,hL,?_⟩
  intro D t ht z
  have rule(u:Occ a d z):Real.exp (score (ray D t) p u.1.1)*F D t u.1.2 ≤ K*Real.exp (t*(U+K)):=by
    calc _≤ Real.exp (t*U)*(K*Real.exp (t*K)):=
              mul_le_mul (amp D t ht _) (h D t ht _).2 (h D t ht _).1 (Real.exp_pos _).le
         _= _:=by rw [mul_add,Real.exp_add];ring
  refine ⟨bulk_nn _ _ _ _ _ (fun c=>(h D t ht c).1) _,?_⟩
  have hc:(Fintype.card (Occ a d z):ℝ)≤N:=by dsimp only [N];exact_mod_cast Fintype.card_subtype_le (fun u:X×C=>a u.1+d u.2=z)
  calc
    _ ≤ ∑_:Occ a d z,K*Real.exp (t*(U+K)):=Finset.sum_le_sum (fun u _=>rule u)
    _ = (Fintype.card (Occ a d z):ℝ)*K*Real.exp (t*(U+K)):=by simp [mul_assoc]
    _ ≤ L*Real.exp (t*L):=by
      apply mul_le_mul _ _ (Real.exp_pos _).le hL.le
      · unfold L;nlinarith [mul_nonneg (sub_nonneg.mpr hc) hk]
      · apply Real.exp_le_exp.mpr;apply mul_le_mul_of_nonneg_left _ (le_trans zero_le_one ht)
        unfold L;nlinarith [mul_nonneg hN hk]

theorem bulk_perturb (p:Table I X) (a:X→G) (d:C→G) (z:G) (F b:C→ℝ) (hF:∀c,0≤F c)
    (α:I→ℝ) (K:ℝ) (h:∀c,|Real.exp (b c)-1|≤K):
    |bulk p a d z (fun c=>F c*Real.exp (b c)) α-bulk p a d z F α|≤K*bulk p a d z F α:=by
  unfold bulk
  rw [←Finset.sum_sub_distrib,Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum;intro u _
  have e:(Real.exp (score α p u.1.1)*(F u.1.2*Real.exp (b u.1.2))-Real.exp (score α p u.1.1)*F u.1.2)=
      (Real.exp (score α p u.1.1)*F u.1.2)*(Real.exp (b u.1.2)-1):=by ring
  have w:0≤Real.exp (score α p u.1.1)*F u.1.2:=mul_nonneg (Real.exp_pos _).le (hF _)
  rw [e,abs_mul,abs_of_nonneg w,mul_comm K];exact mul_le_mul_of_nonneg_left (h _) w

end Release007.Graded.RareBounds
#print axioms Release007.Graded.RareBounds.bulk_envelope
#print axioms Release007.Graded.RareBounds.bulk_perturb