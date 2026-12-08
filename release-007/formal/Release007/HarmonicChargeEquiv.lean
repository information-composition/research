import Release007.HarmonicNormalizedSector
import Release007.InductionQuantumSpectator
/-! # Flatten metric-label and physical charge occurrences: Cartesian products are counted once -/
noncomputable section
open Matrix
open scoped Matrix ComplexOrder BigOperators
namespace Release007.Harmonic
variable {I J G X Y:Type} [AddCommGroup G] [DecidableEq G] [Fintype X] [Fintype Y]

def chargedPhysical (a:X→G) (p:Table I X) (b:I) (den:J→I) (x:X) : G×(J→ℝ) :=
  (a x,fun j=>Real.log (p (den j) x/p b x))

def chargedGrade (H:Graded.Flags I G) (b:I) (den:J→I) (z:MetricFlag H b den) : G×(J→ℝ) :=
  (H.grade z.1,fun j=>Real.log ((metricPool H b den).charge z.2.1.val z.2.2 j))

abbrev chargedFlags (H:Graded.Flags I G) (b:I) (den:J→I) := normalizedFlags H b den (chargedGrade H b den)
abbrev oldIndex (H:Graded.Flags I G) (a:X→G) (t:G) (z:Graded.Occ a H.grade t) := z.val.2
abbrev oldTable (H:Graded.Flags I G) (a:X→G) (p:Table I X) (t:G) := fun (i:I) (z:Graded.Occ a H.grade t)=>p i z.val.1

abbrev ChargeInner (H:Graded.Flags I G) (b:I) (den:J→I) (a:X→G) (p:Table I X) (t:G) (v:J→ℝ) :=
  GradeFiber (totalCharge H b den (oldIndex H a t) (oldTable H a p t)) v
abbrev ChargeOuter (H:Graded.Flags I G) (b:I) (den:J→I) (a:X→G) (p:Table I X) (t:G) (v:J→ℝ) :=
  Graded.Occ (chargedPhysical a p b den) (chargedFlags H b den).grade (t,v)

theorem charge_normalized_grade (H:Graded.Flags I G) (b:I) (den:J→I) (z:MetricFlag H b den) :
    (chargedFlags H b den).grade (normalizedIdx H b den (chargedGrade H b den) z)=chargedGrade H b den z :=
  congrArg (chargedGrade H b den) ((Fintype.equivFin _).symm_apply_apply _)

def upperCharge (H:Graded.Flags I G) (b:I) (den:J→I) (a:X→G) (p:Table I X) (t:G) (v:J→ℝ)
    (z:ChargeInner H b den a p t v) : ChargeOuter H b den a p t v :=
  ⟨(z.val.1.val.1,normalizedIdx H b den (chargedGrade H b den) (metricLabel H b den (oldIndex H a t) z.val)),by
    rw [charge_normalized_grade]
    exact Prod.ext z.val.1.property z.property⟩

def lowerCharge (H:Graded.Flags I G) (b:I) (den:J→I) (a:X→G) (p:Table I X) (t:G) (v:J→ℝ)
    (w:ChargeOuter H b den a p t v) : ChargeInner H b den a p t v := by
  let c:=rawMetricZ H b den (chargedGrade H b den) w.val.2
  let z:Graded.Occ a H.grade t:=⟨(w.val.1,c.1),congrArg Prod.fst w.property⟩
  exact ⟨⟨z,c.2⟩,congrArg Prod.snd w.property⟩

theorem upper_lower_charge (H:Graded.Flags I G) (b:I) (den:J→I) (a:X→G) (p:Table I X) (t:G) (v:J→ℝ)
    (w:ChargeOuter H b den a p t v) : upperCharge H b den a p t v (lowerCharge H b den a p t v w)=w := by
  apply Subtype.ext
  exact Prod.ext rfl ((Fintype.equivFin (MetricFlag H b den)).apply_symm_apply w.val.2)

theorem upperCharge_inj (H:Graded.Flags I G) (b:I) (den:J→I) (a:X→G) (p:Table I X) (t:G) (v:J→ℝ) :
    Function.Injective (upperCharge H b den a p t v) := by
  rintro ⟨⟨⟨⟨x,c⟩,hc⟩,k⟩,hk⟩ ⟨⟨⟨⟨y,f⟩,hf⟩,l⟩,hl⟩ he
  have hx:x=y:=congrArg (fun w:ChargeOuter H b den a p t v=>w.val.1) he
  have heq:Fintype.equivFin (MetricFlag H b den) ⟨c,k⟩=Fintype.equivFin (MetricFlag H b den) ⟨f,l⟩:=
    congrArg (fun w:ChargeOuter H b den a p t v=>w.val.2) he
  have e:(⟨c,k⟩:MetricFlag H b den)=⟨f,l⟩:=(Fintype.equivFin _).injective heq
  have ec:c=f:=congrArg Sigma.fst e
  subst y;subst f
  have ek:k=l:=eq_of_heq (Sigma.mk.inj e).2
  subst l;rfl

def chargeEquiv (H:Graded.Flags I G) (b:I) (den:J→I) (a:X→G) (p:Table I X) (t:G) (v:J→ℝ) :
    ChargeOuter H b den a p t v ≃ ChargeInner H b den a p t v where
  toFun:=lowerCharge H b den a p t v
  invFun:=upperCharge H b den a p t v
  left_inv:=upper_lower_charge H b den a p t v
  right_inv _:=upperCharge_inj H b den a p t v (upper_lower_charge H b den a p t v _)

theorem lower_metric_flag (H:Graded.Flags I G) (b:I) (den:J→I) (a:X→G) (p:Table I X) (t:G) (v:J→ℝ)
    (z:ChargeOuter H b den a p t v) :
    normalizedIdx H b den (chargedGrade H b den)
      (metricLabel H b den (oldIndex H a t) ((chargeEquiv H b den a p t v) z).val)=z.val.2 :=
  congrArg (fun z:ChargeOuter H b den a p t v=>z.val.2) (upper_lower_charge H b den a p t v z)

end Release007.Harmonic
