import Release007.InductionNeutralSecondary

/-! Named arbitrary pair, in the original row alphabet. In a family of
selected sectors factorwise neutral on one fixed pair, the whole (n-state)
replacement follows from the real (n−1)-state induction hypothesis. -/
noncomputable section
namespace Release007.Graded
open Matrix Module
variable {I X Y G:Type*} [Fintype I] [DecidableEq I] [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
  [AddCommGroup G] [DecidableEq G]

def omitEquiv (i:I):({h:I//h≠i} ⊕ Unit) ≃ I where
  toFun:=Sum.elim Subtype.val (fun _=>i)
  invFun h:=if hh:h=i then .inr () else .inl ⟨h,hh⟩
  left_inv:=by rintro (⟨h,hh⟩|⟨⟩) <;> simp [*]
  right_inv:=by intro h; by_cases hh:h=i <;> simp [hh]

theorem neutral_secondary [IsTorsionFree ℤ (G×ℝ)]
    (i j:I) (hji:j≠i) (ih:SelectedGradeStatement (Fintype.card I-1))
    (P:Table I X) (Q:Table I Y) (a:X→G) (b:Y→G) (H:Flags I G) (U:Set G)
    (hp:Positive P) (hq:Positive Q) (hs:∀t∈U,quantumSector P Q a b H t)
    (hn:∀t∈U,AtomsNeutral P Q a b H i j t) : SelectedReplacement P Q a b H U := by
  classical
  let e:=omitEquiv i
  let J:{h:I//h≠i}:=⟨j,hji⟩
  have hev:Fintype.card {h:I//h≠i}+1=Fintype.card I := by simpa using Fintype.card_congr e
  have hi':SelectedGradeStatement (Fintype.card {h:I//h≠i}) := (by omega : Fintype.card {h:I//h≠i}=Fintype.card I-1) ▸ ih
  have hh:=neutral_secondary_sum hi' (P ∘ e) (Q ∘ e) a b (H.pullRows e) J U (fun h=>hp (e h)) (fun h=>hq (e h))
      (fun t ht=>quantum_restrict_rows P Q a b H t e (hs t ht)) (fun t ht=>hn t ht)
  have hab:=selected_restrict_rows _ _ _ _ _ _ e.symm hh
  have heq:(H.pullRows e).pullRows e.symm=H:=by cases H; simp [Flags.pullRows,Function.comp_def]
  simpa only [heq,Function.comp_def,Equiv.apply_symm_apply] using hab
end Release007.Graded
#print axioms Release007.Graded.neutral_secondary