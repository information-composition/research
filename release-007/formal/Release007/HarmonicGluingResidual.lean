import Release007.HarmonicGluingMix
/-! # Exact identities for the actual classical residual tables of the mixed true partial map
Not mere inequalities on approximants: these are the finite tables seen by the comparison theorem. -/
noncomputable section
open scoped BigOperators
namespace Release007.StrictRaw
variable {I X Y S:Type} [Fintype I] [DecidableEq I] [Fintype X] [Fintype Y] [Fintype S]
theorem score_equiv (P:Table I X) (Q:Table I Y) (e:X≃Y)
    (h:∀i x,P i x=Q i (e x)) (β:I→ℝ) (x:X):Graded.score β P x=Graded.score β Q (e x):=by simp [Graded.score,h]
theorem moment_equiv (P:Table I X) (Q:Table I Y) (e:X≃Y)
    (h:∀i x,P i x=Q i (e x)) (α:I→ℝ):Analytic.moment P α=Analytic.moment Q α:=by
  change ∑x,Real.exp (Graded.score α P x)=∑y,Real.exp (Graded.score α Q y)
  simp_rw [score_equiv P Q e h];exact e.sum_comp (fun y=>Real.exp (Graded.score α Q y))
theorem kl_equiv (P:Table I X) (Q:Table I Y) (e:X≃Y)
    (h:∀i x,P i x=Q i (e x)) (i j:I):kl P i j=kl Q i j:=by simp only [kl,h];exact e.sum_comp (fun y=>Q i y*(Real.log (Q i y)-Real.log (Q j y)))
theorem mass_equiv (P:Table I X) (Q:Table I Y) (e:X≃Y)
    (h:∀i x,P i x=Q i (e x)) (i:I):mass P i=mass Q i:=by simp only [mass,h];exact e.sum_comp (Q i)

variable [DecidableEq S] {A:S→Type} [∀s,Fintype (A s)] (P:(s:S)→Table I (A s)) (w:Table I S)
theorem moment_slices (hp:∀s,Positive (P s)) (hw:Positive w) (α:I→ℝ):
    Analytic.moment (Graded.sliceTable P w) α=∑s,Real.exp (Graded.score α w s)*Analytic.moment (P s) α:=by
  change ∑z,Real.exp (Graded.score α (Graded.sliceTable P w) z)=_
  simp only [Fintype.sum_sigma,Graded.score_slice P w hw hp,Real.exp_add,Analytic.moment,Finset.mul_sum]
  rfl
theorem kl_slices (hp:∀s,Positive (P s)) (hw:Positive w) (i j:I):
    kl (Graded.sliceTable P w) i j=∑s,w i s*(kl (P s) i j+mass (P s) i*(Real.log (w i s)-Real.log (w j s))):=by
  change (∑z,Graded.sliceTable P w i z*(Real.log (Graded.sliceTable P w i z)-Real.log (Graded.sliceTable P w j z)))=_
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl;intro s _
  exact kl_scale (fun i=>w i s) (P s) (fun i=>hw i s) (hp s) i j
theorem mass_slices (i:I):mass (Graded.sliceTable P w) i=∑s,w i s*mass (P s) i:=by
  simp only [mass,Graded.sliceTable,Fintype.sum_sigma,Finset.mul_sum]
end Release007.StrictRaw

namespace Release007.Graded.RawFlagTable
open StrictRaw
variable {I C X Y G S:Type} [Fintype I] [DecidableEq I] [Fintype C] [Fintype X] [Fintype Y] [Fintype S] [DecidableEq S]
  [Nonempty S] [AddCommGroup G] [DecidableEq G]
theorem sector_positive (R:RawFlagTable I C) (p:Table I X) (a:X→G) (d:C→G) (t:G) (hp:Positive p):
    Positive (R.sector p a d t):=fun i x=>mul_pos (hp i _) (R.pos _ i _)
variable (R:S→RawFlagTable I C) (w:Table I S) (hw:Positive w) (d:C→G) (p:Table I X) (q:Table I Y) (a:X→G) (b:Y→G) (t:G)
variable (D:(s:S)→Peel ((R s).sector p a d t) ((R s).sector q b d t))
theorem input_moment (hp:Positive p) (α:I→ℝ):Analytic.moment (AllP R w hw d p q a b t D).leftoverSource α=
    ∑s,Real.exp (score α w s)*Analytic.moment (D s).leftoverSource α:=
  (moment_equiv _ _ _ (residual_input_row R w hw d p q a b t D) α).trans
    (moment_slices _ w (fun s=>(D s).leftover_source_pos ((R s).sector_positive _ _ _ _ hp)) hw α)
theorem output_moment (hq:Positive q) (α:I→ℝ):Analytic.moment (AllP R w hw d p q a b t D).leftoverTarget α=
    ∑s,Real.exp (score α w s)*Analytic.moment (D s).leftoverTarget α:=
  (moment_equiv _ _ _ (residual_output_row R w hw d p q a b t D) α).trans
    (moment_slices _ w (fun s=>(D s).leftover_target_pos ((R s).sector_positive _ _ _ _ hq)) hw α)
theorem residual_moments (hp:Positive p) (hq:Positive q) (α:I→ℝ):
    Analytic.moment (AllP R w hw d p q a b t D).leftoverSource α-Analytic.moment (AllP R w hw d p q a b t D).leftoverTarget α=
      ∑s,Real.exp (score α w s)*(Analytic.moment (D s).leftoverSource α-Analytic.moment (D s).leftoverTarget α):=by
  rw [input_moment R w hw d p q a b t D hp,output_moment R w hw d p q a b t D hq]
  simp [mul_sub,Finset.sum_sub_distrib]

theorem residual_masses (i:I):mass (AllP R w hw d p q a b t D).leftoverSource i-mass (AllP R w hw d p q a b t D).leftoverTarget i=
    ∑s,w i s*(mass (D s).leftoverSource i-mass (D s).leftoverTarget i):=by
  rw [mass_equiv _ _ _ (residual_input_row R w hw d p q a b t D),mass_equiv _ _ _ (residual_output_row R w hw d p q a b t D)]
  rw [mass_slices,mass_slices];simp only [mul_sub,Finset.sum_sub_distrib]
theorem residual_entropies (hp:Positive p) (hq:Positive q) (i j:I):
    kl (AllP R w hw d p q a b t D).leftoverSource i j-kl (AllP R w hw d p q a b t D).leftoverTarget i j=
      ∑s,w i s*((kl (D s).leftoverSource i j-kl (D s).leftoverTarget i j)+
               (mass (D s).leftoverSource i-mass (D s).leftoverTarget i)*(Real.log (w i s)-Real.log (w j s))):=by
  rw [kl_equiv _ _ _ (residual_input_row R w hw d p q a b t D),kl_equiv _ _ _ (residual_output_row R w hw d p q a b t D)]
  rw [kl_slices _ w (fun s=>(D s).leftover_source_pos ((R s).sector_positive _ _ _ _ hp)) hw,
    kl_slices _ w (fun s=>(D s).leftover_target_pos ((R s).sector_positive _ _ _ _ hq)) hw,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl;intro s _;ring
theorem input_score (hp:Positive p) (β:I→ℝ) (z:(AllP R w hw d p q a b t D).Unused):score β (AllP R w hw d p q a b t D).leftoverSource z=
    score β w (unusedEquiv R w hw d p q a b t D z).1+
      score β (D (unusedEquiv R w hw d p q a b t D z).1).leftoverSource (unusedEquiv R w hw d p q a b t D z).2:=
  (score_equiv _ _ _ (residual_input_row R w hw d p q a b t D) β z).trans
    (score_slice _ w hw (fun s=>(D s).leftover_source_pos ((R s).sector_positive _ _ _ _ hp)) β _)
theorem output_score (hq:Positive q) (β:I→ℝ) (z:(AllP R w hw d p q a b t D).Unfilled):score β (AllP R w hw d p q a b t D).leftoverTarget z=
    score β w (unfilledEquiv R w hw d p q a b t D z).1+
      score β (D (unfilledEquiv R w hw d p q a b t D z).1).leftoverTarget (unfilledEquiv R w hw d p q a b t D z).2:=
  (score_equiv _ _ _ (residual_output_row R w hw d p q a b t D) β z).trans
    (score_slice _ w hw (fun s=>(D s).leftover_target_pos ((R s).sector_positive _ _ _ _ hq)) β _)
end Release007.Graded.RawFlagTable
#print axioms Release007.Graded.RawFlagTable.residual_moments
#print axioms Release007.Graded.RawFlagTable.residual_entropies

