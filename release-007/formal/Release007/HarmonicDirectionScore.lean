import Release007.HarmonicRestoreLayout
/-! # Exterior score of every original and restored helper letter is its assigned height plus one constant -/
noncomputable section
open scoped BigOperators
namespace Release007.Harmonic.ExteriorLayout
variable {I R J G X Y F:Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [AddCommGroup G] [DecidableEq G]

def spike (k:I) (c:ℝ) (i:I) := if i=k then c else 0
lemma sum_spike (k:I) (c:ℝ) (l:I→ℝ) : ∑i,spike k c i*l i=c*l k := by simp [spike,ite_mul]

def beta (L:ExteriorLayout I R J) (u:J→ℝ) (i:I) :=
  spike L.apex 1 i - spike (L.keep L.anchor) (1-∑j,u j) i - ∑j,spike (L.denom (some j)) (u j) i

lemma score_values (L:ExteriorLayout I R J) (u:J→ℝ) (p:Table I X) (x:X) :
    Graded.score (L.beta u) p x=Real.log (p L.apex x)-
    (1-∑j,u j)*Real.log (p (L.keep L.anchor) x) -∑j,u j*Real.log (p (L.denom (some j)) x) := by
  simp only [Graded.score,beta,sub_mul,Finset.sum_sub_distrib,Finset.sum_mul,sum_spike,one_mul]
  rw [Finset.sum_comm (f:=fun i j=>spike (L.denom (some j)) (u j) i*Real.log (p i x))]
  simp only [sum_spike]

theorem score_physical (L:ExteriorLayout I R J) (u:J→ℝ) (p:Table I X) (hp:Positive p) (a:X→G) (x:X) :
    Graded.score (L.beta u) p x=(augmentedPhysical a p L.denom L.apex u x).1.2 := by
  have h:=physical_apex_log p hp L.denom L.apex u x
  simp only [Real.log_div (hp _ _).ne' (hp _ _).ne',mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul] at h
  change Real.log _+(_-(∑j,u j)*Real.log (p (L.keep L.anchor) x))=Real.log _-Real.log _ at h
  rw [L.score_values]
  change _=Real.log (gradeFactor p L.denom L.apex u x)
  change _=Real.log (p L.apex x)-Real.log (p (L.keep L.anchor) x) at h
  simp only [sub_mul,one_mul];linarith

def shift [Fintype F] (L:ExteriorLayout I R J) (u:J→ℝ) (g:F→(G×ℝ)×(J→ℝ)) (D:Table R F) :=
  (∑j,u j*Real.log (Graded.tiltMass (D L.anchor) g (omitChar u (some j))))-
    Real.log (Graded.tiltMass (D L.anchor) g (omitChar u none))

theorem restored_log [Fintype F] [Nonempty F] (L:ExteriorLayout I R J) (u:J→ℝ) (g:F→(G×ℝ)×(J→ℝ))
    (D:Table R F) (hp:Positive D) (f:F) (j:Option J) :
    Real.log (L.restored u g D (L.order (Sum.inr j)) f)=
      omitChar u j (g f)+Real.log (D L.anchor f)-Real.log (Graded.tiltMass (D L.anchor) g (omitChar u j)) := by
  rw [L.restored_omit]
  unfold Graded.tiltRow
  rw [Real.log_div (mul_pos (Real.exp_pos _) (hp _ _)).ne' (Graded.tiltMass_pos _ (hp L.anchor) _ _).ne',
    Real.log_mul (Real.exp_pos _).ne' (hp _ _).ne',Real.log_exp]

theorem score_restored [Fintype F] [Nonempty F] (L:ExteriorLayout I R J) (u:J→ℝ) (g:F→(G×ℝ)×(J→ℝ))
    (D:Table R F) (hp:Positive D) (f:F) :
    Graded.score (L.beta u) (L.restored u g D) f=(g f).1.2+L.shift u g D := by
  rw [L.score_values]
  simp only [denom,apex,L.restored_keep,L.restored_log u g D hp]
  change (g f).1.2+(∑j,u j*(g f).2 j)+Real.log (D L.anchor f)-_-
    (1-∑j,u j)*Real.log (D L.anchor f) -
    (∑j,u j*((g f).2 j+Real.log (D L.anchor f)-Real.log (Graded.tiltMass (D L.anchor) g (omitChar u (some j)))))=_
  simp only [shift,mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.sum_mul]
  ring

theorem product_score (β:I→ℝ) (p:Table I X) (D:Table I F) (hp:Positive p) (hD:Positive D) (x:X) (f:F) :
    Graded.score β (product p D) (x,f)=Graded.score β p x+Graded.score β D f := by
  simp only [Graded.score,product,Real.log_mul (hp _ _).ne' (hD _ _).ne',mul_add,Finset.sum_add_distrib]

end Release007.Harmonic.ExteriorLayout
