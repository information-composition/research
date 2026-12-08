import Release007.HarmonicActiveCoordinates
import Release007.InductionPartial
import Release007.InductionReindex
/-! # Restore every original physical hypothesis via the conserved characters, with its actual score -/
noncomputable section
open Matrix
open scoped Matrix ComplexOrder BigOperators
namespace Release007.Harmonic
variable {I R J G X Y F:Type} [Fintype J] [DecidableEq J] [AddCommGroup G] [DecidableEq G]

/-- Retained hypotheses (including one distinguished anchor), and omitted
apex/nonanchor denominators. The equivalence prohibits silently missing/duplicating rows. -/
structure ExteriorLayout (I R J:Type) where
  order : (R⊕Option J)≃I
  anchor : R

namespace ExteriorLayout
def keep (L:ExteriorLayout I R J) (r:R) := L.order (Sum.inl r)
def denom (L:ExteriorLayout I R J) : Option J→I
  | none=>L.keep L.anchor
  | some j=>L.order (Sum.inr (some j))
def apex (L:ExteriorLayout I R J) := L.order (Sum.inr none)

def omitChar (u:J→ℝ) : Option J→((G×ℝ)×(J→ℝ))→+ℝ
  | none=>activeHom u none
  | some j=>activeHom u (some (some j))

theorem physical_omitted (L:ExteriorLayout I R J) (u:J→ℝ) (a:X→G) (p:Table I X) (hp:Positive p)
    (x:X) (j:Option J) : p (L.order (Sum.inr j)) x=
    Real.exp (omitChar u j (augmentedPhysical a p L.denom L.apex u x))*p (L.keep L.anchor) x := by
  have e:=physical_active_vector a p hp L.denom L.apex u x
  let tag:ActiveIndex J:=j.elim none (fun j=>some (some j))
  have eq: Real.log (p (L.order (Sum.inr j)) x/p (L.keep L.anchor) x)=
      omitChar u j (augmentedPhysical a p L.denom L.apex u x):=by
    cases j with
    | none=>exact congrFun e none
    | some j=>exact congrFun e (some (some j))
  rw [←eq,Real.exp_log (div_pos (hp _ _) (hp _ _)),div_mul_cancel₀ _ (hp _ _).ne']

def restored [Fintype F] (L:ExteriorLayout I R J) (u:J→ℝ) (g:F→(G×ℝ)×(J→ℝ)) (D:Table R F) : Table I F :=
  fun i=>Sum.elim D (fun j=>Graded.tiltRow (D L.anchor) g (omitChar u j)) (L.order.symm i)

theorem restored_keep [Fintype F] (L:ExteriorLayout I R J) (u:J→ℝ) (g:F→(G×ℝ)×(J→ℝ)) (D:Table R F) (j:R) :
    L.restored u g D (L.keep j)=D j := by simp only [restored,keep,Equiv.symm_apply_apply,Sum.elim_inl]

theorem restored_omit [Fintype F] (L:ExteriorLayout I R J) (u:J→ℝ) (g:F→(G×ℝ)×(J→ℝ)) (D:Table R F) (j:Option J) :
    L.restored u g D (L.order (Sum.inr j))=Graded.tiltRow (D L.anchor) g (omitChar u j) := by
  simp only [restored,Equiv.symm_apply_apply,Sum.elim_inr]

theorem restored_prob [Fintype F] [Nonempty F] (L:ExteriorLayout I R J) (u:J→ℝ)
    (g:F→(G×ℝ)×(J→ℝ)) (D:Table R F) (hp:Positive D) (hn:Normalized D) :
    Positive (L.restored u g D) ∧ Normalized (L.restored u g D) := by
  obtain ⟨p,n⟩:=Graded.restored_rows_probability D hp hn g L.anchor (omitChar u)
  exact ⟨fun i x=>p (L.order.symm i) x,fun i=>n (L.order.symm i)⟩

theorem restored_compares [Fintype X] [Fintype Y] [Fintype F] [DecidableEq (J→ℝ)]
    (L:ExteriorLayout I R J) (u:J→ℝ) (p:Table I X) (q:Table I Y) (hp:Positive p) (hq:Positive q)
    (a:X→G) (b:Y→G) (g:F→(G×ℝ)×(J→ℝ)) (D:Table R F) (t:(G×ℝ)×(J→ℝ))
    (h:Graded.classicalSector (p ∘ L.keep) (q ∘ L.keep) (augmentedPhysical a p L.denom L.apex u)
      (augmentedPhysical b q L.denom L.apex u) g D t) :
    Graded.classicalSector p q (augmentedPhysical a p L.denom L.apex u)
      (augmentedPhysical b q L.denom L.apex u) g (L.restored u g D) t := by
  let A:=fun j=>p (L.order (Sum.inr j))
  let B:=fun j=>q (L.order (Sum.inr j))
  have he:=Graded.classicalSector_restore (p ∘ L.keep) (q ∘ L.keep) _ _ g D L.anchor (omitChar u) t
    A B (fun j x=>L.physical_omitted u a p hp x j) (fun j y=>L.physical_omitted u b q hq y j) h
  have restored:=Graded.classical_restrict_rows _ _ _ _ _ _ _ L.order.symm he
  have ep : (Sum.elim (p ∘ L.keep) A) ∘ L.order.symm=p:=by
    funext i; obtain ⟨j,rfl⟩:=L.order.surjective i;cases j <;>simp [A,keep]
  have eq : (Sum.elim (q ∘ L.keep) B) ∘ L.order.symm=q:=by
    funext i; obtain ⟨j,rfl⟩:=L.order.surjective i;cases j <;>simp [B,keep]
  rw [ep,eq] at restored
  exact restored

end ExteriorLayout
end Release007.Harmonic
