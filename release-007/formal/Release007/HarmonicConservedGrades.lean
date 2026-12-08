import Release007.HarmonicPhysicalRefinement
/-! # The full refined physical comparator preserves every individual logarithmic denominator charge -/
noncomputable section
open Matrix
open scoped Matrix ComplexOrder BigOperators
namespace Release007.Harmonic
variable {I J G X Y N:Type} [Fintype X] [Fintype Y] [Fintype N]

def PrefixPool.keyWeight {C:Type} (P:PrefixPool J C) (k:P.Key) (j:J) : ℝ :=
  ((P.family.normed k.1.out j)⁻¹ k.2 k.2).re

lemma keyWeight_key {C:Type} (P:PrefixPool J C) (t:P.Tag) (l:Fin (P.factorDim t)) (j:J) :
    P.keyWeight (P.key t l) j=P.basisWeight t l j := rfl

def physicalRatio (p:Table I X) (q:Table I Y) (b:I) (den:J→I) (x:X) (y:Y) (j:J) : ℝ :=
  (q (den j) y/q b y)/(p (den j) x/p b x)
lemma physicalRatio_pos (p:Table I X) (q:Table I Y) (b:I) (den:J→I) (hp:Positive p) (hq:Positive q)
    (x:X) (y:Y) (j:J) : 0<physicalRatio p q b den x y j :=
  div_pos (div_pos (hq _ _) (hq _ _)) (div_pos (hp _ _) (hp _ _))

def logRay {C:Type} (P:PrefixPool J C) (f:C) (t:P.Local f) (r:J→ℝ) (j:J) : ℝ :=
  Real.log (r j)+Real.log (P.charge t.1.val t.2 j)

theorem profile_logRay {C:Type} (P:PrefixPool J C) (c o:C) (f:P.Local c) (g:P.Local o)
    (a b:J→ℝ) (ha:∀j,0<a j) (hb:∀j,0<b j)
    (ht:g.1.val=nextTag P (fun j=>(b j/a j)⁻¹) f.1.val)
    (hk:P.key g.1.val g.2=P.key f.1.val f.2) :
    logRay P c f a=logRay P o g b := by
  funext j
  have hweight := congrArg (fun k:P.Key => P.keyWeight k j) hk
  simp only [keyWeight_key] at hweight
  have hm : g.1.val.2 j=f.1.val.2 j/(b j/a j)⁻¹ := congrFun (congrArg Prod.snd ht) j
  have hi := P.charge_scale_pos c f.1 j
  have ho := P.charge_scale_pos o g.1 j
  have hw := P.weight_pos f.1.val f.2 j
  unfold logRay PrefixPool.charge
  rw [hweight,←Real.log_mul (ha j).ne' (div_pos hw hi).ne',←Real.log_mul (hb j).ne' (div_pos hw ho).ne']
  congr 1
  rw [hm];field_simp [(ha j).ne',(hb j).ne',hi.ne']

/-- Every individual nonzero refined Kraus operator preserves its exact full
vector (26). There is no approximation or measurable/continuous-selector
assumption, nor do we assume commuting original denominator states. -/
theorem actual_log_conservation (H:Graded.Flags I G) (b:I) (den:J→I)
    (src:X→Fin H.count) (dst:Y→Fin H.count) (p:Table I X) (q:Table I Y) (hp:Positive p) (hq:Positive q)
    (K:Channel (fun x=>Fin (H.dim (src x))) (fun y=>Fin (H.dim (dst y))) N)
    (hc:∀x y n j,(K x y n)ᴴ*((H.block (den j) (dst y))⁻¹*H.block b (dst y))=
      (physicalRatio p q b den x y j:ℂ) • (((H.block (den j) (src x))⁻¹*H.block b (src x))*(K x y n)ᴴ))
    (z:localMetricFlags H b den src) (w:localMetricFlags H b den dst) (n:N)
    (hn:rawRouted H b den src dst K z w n≠0) :
    let P:=poolOfFlags H b den
    logRay P (src z.1) z.2 (fun j=>p (den j) z.1/p b z.1)=
      logRay P (dst w.1) w.2 (fun j=>q (den j) w.1/q b w.1) := by
  obtain ⟨ht,hk⟩:=physical_refinement_graded H b den src dst K (physicalRatio p q b den)
    (physicalRatio_pos p q b den hp hq) hc z w n hn
  exact profile_logRay (poolOfFlags H b den) _ _ z.2 w.2 _ _
    (fun j=>div_pos (hp _ _) (hp _ _)) (fun j=>div_pos (hq _ _) (hq _ _)) ht hk

end Release007.Harmonic

