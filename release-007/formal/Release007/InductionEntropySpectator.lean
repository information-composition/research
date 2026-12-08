import Release007.InductionPairVertex
import Release007.InductionPadFlags
import Release007.InductionTiltedProjection

/-! With arbitrary row-dependent spectators, the entropy contains an extra
explicit log-weight term. This term cancels on a matched old sector, but must
not be silently discarded under TNI. Both helper- and physical-side padding
are identified with the actual finite spectra. -/
noncomputable section
namespace Release007.Graded
open Matrix Induction
open scoped BigOperators Pointwise ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 800000
variable {I G X S T:Type*} [Fintype X] [Fintype S] [AddCommGroup G] [DecidableEq G]

def extGrade (a:X→G) (d:S→G) : X×S→G:= fun z=>a z.1+d z.2

theorem spectator_sum {F:Type*} [Fintype F] {R:Type*} [AddCommMonoid R] (a:X→G) (g:F→G) (d:S→G) (t:G)
    (v:X→S→F→R) :
    (∑z:Occ (extGrade a d) g t,v z.1.1.1 z.1.1.2 z.1.2)=∑s,∑z:Occ a g (t-d s),v z.1.1 s z.1.2 := by
  classical
  let e:=spectatorOcc a g d t
  let f:=fun z:(Σs,Occ a g (t-d s))=>v z.2.1.1 z.1 z.2.1.2
  calc _=∑z,f (e z) := rfl
       _=∑z,f z:=e.sum_comp f
       _= _ := Fintype.sum_sigma f

theorem occMass_spectator (P:Table I X) (a:X→G) (H:Flags I G) (R:Table I S) (d:S→G) (h:I) (t:G) :
    occMass (product P R) (extGrade a d) H h t = ∑s,R h s*occMass P a H h (t-d s) := by
  unfold occMass product
  rw [spectator_sum a H.grade d t (fun x s c=>P h x*R h s*traceTable H h c)]
  apply Finset.sum_congr rfl;intro s _
  rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro z _;ring

private theorem twiceKL {N:Type*} [Fintype N] [DecidableEq N] (A B:Operator N) (ha:A.PosDef) (hb:B.PosDef)
    (p q u v:ℝ) (hp:0<p) (hq:0<q) (hu:0<u) (hv:0<v) :
    rawKL ((p*u) • A) ((q*v) • B)=u*(Real.log (u/v)*(p*A.trace.re)+rawKL (p • A) (q • B)) := by
  have eq:=rawKL_scaled (p • A) (q • B) (ha.smul hp) (hb.smul hq) u v hu hv
  rw [smul_smul,smul_smul,mul_comm u p,mul_comm v q] at eq
  simp only [Matrix.trace_smul,Complex.smul_re,smul_eq_mul] at eq
  rw [eq];ring

theorem sectorKL_spectator (P:Table I X) (hp:Positive P) (a:X→G) (H:Flags I G) (R:Table I S) (hr:Positive R)
    (d:S→G) (i j:I) (t:G) :
    sectorKL (product P R) (extGrade a d) H i j t =
      ∑s,R i s*(Real.log (R i s/R j s)*occMass P a H i (t-d s)+sectorKL P a H i j (t-d s)) := by
  unfold sectorKL product occMass
  rw [spectator_sum a H.grade d t (fun x s c=>rawKL ((P i x*R i s) • H.block i c) ((P j x*R j s) • H.block j c))]
  apply Finset.sum_congr rfl;intro s _
  simp only [twiceKL _ _ (H.faithful _ _) (H.faithful _ _) _ _ _ _ (hp _ _) (hp _ _) (hr _ _) (hr _ _),
    ←Finset.mul_sum,Finset.sum_add_distrib,traceTable]

theorem occMass_pad (P:Table I X) (a:X→G) (H:Flags I G) (R:Table I S) (hr:Positive R) (hn:Normalized R)
    (d:S→G) (i:I) (t:G):
    occMass P a (padFlags H d R hr hn) i t=occMass (product P R) (extGrade a d) H i t := by
  classical
  let e:=padOcc a H d R hr hn t
  let f:=fun z:Occ (extGrade a d) H.grade t=>P i z.1.1.1*R i z.1.1.2*traceTable H i z.1.2
  calc _=∑z,f (e z) := by
          unfold occMass;apply Finset.sum_congr rfl;intro z _
          change P i z.1.1*traceTable (padFlags H d R hr hn) i z.1.2=_
          rw [padFlags_trace];dsimp only [f,e,padOcc,Equiv.coe_fn_mk];ring
       _=∑z,f z:=e.sum_comp f
       _=_:=rfl

theorem sectorKL_pad (P:Table I X) (a:X→G) (H:Flags I G) (R:Table I S) (hr:Positive R) (hn:Normalized R)
    (d:S→G) (i j:I) (t:G):
    sectorKL P a (padFlags H d R hr hn) i j t=sectorKL (product P R) (extGrade a d) H i j t := by
  classical
  let e:=padOcc a H d R hr hn t
  let f:=fun z:Occ (extGrade a d) H.grade t=>rawKL ((P i z.1.1.1*R i z.1.1.2) • H.block i z.1.2)
      ((P j z.1.1.1*R j z.1.1.2) • H.block j z.1.2)
  calc _=∑z,f (e z) := by
          unfold sectorKL;apply Finset.sum_congr rfl;intro z _
          change rawKL (P i z.1.1 • (R i (padEquiv H S z.1.2).2 • H.block i (padEquiv H S z.1.2).1))
             (P j z.1.1 • (R j (padEquiv H S z.1.2).2 • H.block j (padEquiv H S z.1.2).1))=_
          rw [smul_smul,smul_smul];rfl
       _=∑z,f z:=e.sum_comp f
       _=_:=rfl

end Release007.Graded
#print axioms Release007.Graded.sectorKL_spectator
#print axioms Release007.Graded.sectorKL_pad