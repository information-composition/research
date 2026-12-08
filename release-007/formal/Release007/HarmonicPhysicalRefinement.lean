import Release007.HarmonicMetricFrames
import Release007.HarmonicExpandedChannel
/-! # The complete, noncommuting, positive metric refinement of a genuine acquired prefix comparison -/
noncomputable section
open Matrix
open scoped Matrix ComplexOrder BigOperators
namespace Release007.Harmonic
variable {I J G X Y N:Type} [Fintype X] [Fintype Y] [Fintype N]

abbrev framesAt (H:Graded.Flags I G) (b:I) (den:J→I) (c:Fin H.count) :=
  (poolOfFlags H b den).metricFrames c (H.block b c) (H.faithful b c)

theorem physical_twist_forward (H:Graded.Flags I G) (b:I) (den:J→I) (c o:Fin H.count)
    (K:Matrix (Fin (H.dim o)) (Fin (H.dim c)) ℂ) (γ:J→ℝ) (hγ:∀j,0<γ j)
    (h:∀j,Kᴴ*((H.block (den j) o)⁻¹*H.block b o)=(γ j:ℂ) • (((H.block (den j) c)⁻¹*H.block b c)*Kᴴ)) :
    let P := poolOfFlags H b den
    let Z := (root (H.block b o))⁻¹*K*root (H.block b c)
    ∀j,Z*P.rel c j=(((γ j)⁻¹:ℝ):ℂ) • (P.rel o j*Z) := by
  let P:=poolOfFlags H b den
  let B:=root (H.block b c)*Kᴴ*(root (H.block b o))⁻¹
  have hp j : B*P.rel o j=(γ j:ℂ) • (P.rel c j*B):=
    twist_intertwiner _ _ _ _ (H.faithful b c) (H.faithful b o) Kᴴ _ (h j)
  dsimp only
  intro j
  have t := P.adjoint_scales o c γ hγ B hp j
  simpa only [B,Matrix.conjTranspose_mul,(root_pd _ (H.faithful b o)).inv.isHermitian.eq,
    (root_pd _ (H.faithful b c)).isHermitian.eq,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc,Complex.ofReal_inv] using t

abbrev localMetricFlags (H:Graded.Flags I G) (b:I) (den:J→I) {X:Type} (src:X→Fin H.count) :=
  Expanded (fun x=>framesAt H b den (src x))
def metricLabel (H:Graded.Flags I G) (b:I) (den:J→I) {X:Type} (src:X→Fin H.count)
    (z:localMetricFlags H b den src) : MetricFlag H b den := ⟨src z.1,z.2⟩
abbrev rawRouted (H:Graded.Flags I G) (b:I) (den:J→I) (src:X→Fin H.count) (dst:Y→Fin H.count)
    (K:Channel (fun x=> Fin (H.dim (src x))) (fun y=>Fin (H.dim (dst y))) N) :=
  routedChannel (fun x=>framesAt H b den (src x)) (fun y=>framesAt H b den (dst y)) K

theorem physical_refinement (H:Graded.Flags I G) (b:I) (den:J→I)
    (src:X→Fin H.count) (dst:Y→Fin H.count) (p:Table I X) (q:Table I Y)
    (K:Channel (fun x=>Fin (H.dim (src x))) (fun y=>Fin (H.dim (dst y))) N) (hc:Capped K)
    (he:RowEvents (fun i x=>(p i x:ℂ) • H.block i (src x)) (fun i y=>(q i y:ℂ) • H.block i (dst y)) K)
    (γ:X→Y→J→ℝ) (hγ:∀x y j,0<γ x y j)
    (hp:∀x y n j,(K x y n)ᴴ*((H.block (den j) (dst y))⁻¹*H.block b (dst y))=
      (γ x y j:ℂ) • (((H.block (den j) (src x))⁻¹*H.block b (src x))*(K x y n)ᴴ)) :
    Capped (rawRouted H b den src dst K) ∧
    RowEvents (fun i (z:localMetricFlags H b den src)=>(p i z.1:ℂ) • flagState H b den (metricLabel H b den src z) i)
      (fun i (w:localMetricFlags H b den dst)=>(q i w.1:ℂ) • flagState H b den (metricLabel H b den dst w) i)
      (rawRouted H b den src dst K) := by
  let P:=poolOfFlags H b den
  let U:=fun x=>framesAt H b den (src x)
  let V:=fun y=>framesAt H b den (dst y)
  have hr (x y n) : Routing (U x) (V y) (K x y n) :=
    P.physical_routing _ _ _ _ (H.faithful b _) (H.faithful b _) (K x y n) (fun j=>(γ x y j)⁻¹)
      (fun j=>inv_pos.mpr (hγ x y j)) (physical_twist_forward H b den _ _ (K x y n) (γ x y) (hγ x y) (hp x y n))
  refine ⟨routed_cap U V K hr hc,?_⟩
  have h := routed_rows U V K hr _ _ he
  have state {W:Type} (f:W→Fin H.count) (r:Table I W) (i:I) (z:localMetricFlags H b den f) :
      observedRows (fun x=>framesAt H b den (f x)) (fun i x=>(r i x:ℂ) • H.block i (f x)) i z=
      (r i z.1:ℂ) • flagState H b den (metricLabel H b den f z) i := by
    rcases z with ⟨x,z⟩
    let X := P.sliceFrame (f x) z.1 z.2
    change metricRead (H.block b (f x)) X*((r i x:ℂ) • H.block i (f x))*(metricRead (H.block b (f x)) X)ᴴ=
      (r i x:ℂ) • metricState (H.block b (f x)) X (H.block i (f x))
    rw [metricState_read _ _ _ (H.faithful b _) (P.slice_iso (f x) z.1 z.2),Matrix.mul_smul,Matrix.smul_mul]
  intro i w
  simpa only [U,V,state] using h i w

theorem physical_refinement_graded (H:Graded.Flags I G) (b:I) (den:J→I)
    (src:X→Fin H.count) (dst:Y→Fin H.count)
    (K:Channel (fun x=>Fin (H.dim (src x))) (fun y=>Fin (H.dim (dst y))) N)
    (γ:X→Y→J→ℝ) (hγ:∀x y j,0<γ x y j)
    (hp:∀x y n j,(K x y n)ᴴ*((H.block (den j) (dst y))⁻¹*H.block b (dst y))=
      (γ x y j:ℂ) • (((H.block (den j) (src x))⁻¹*H.block b (src x))*(K x y n)ᴴ))
    (z:localMetricFlags H b den src) (w:localMetricFlags H b den dst) (n:N)
    (hn:rawRouted H b den src dst K z w n≠0) :
    let P:=poolOfFlags H b den
    w.2.1.val=nextTag P (fun j=>(γ z.1 w.1 j)⁻¹) z.2.1.val ∧
      P.key w.2.1.val w.2.2=P.key z.2.1.val z.2.2 := by
  let P:=poolOfFlags H b den
  exact P.coef_profile _ _ _ _ (H.faithful b _) (H.faithful b _) (K z.1 w.1 n)
    (fun j=>(γ z.1 w.1 j)⁻¹) (fun j=>inv_pos.mpr (hγ z.1 w.1 j))
    (physical_twist_forward H b den _ _ _ _ (hγ z.1 w.1) (hp z.1 w.1 n)) z.2 w.2 hn

end Release007.Harmonic

