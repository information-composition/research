import Release007.InductionRelativeRigidity
import Release007.InductionRelativeScale
import Release007.InductionLaurentAtoms
import Release007.InductionHeterogeneous

/-! In a genuine physical/quantum product sector the ordered modular
log-likelihood law is exactly a coefficient of a nested group-ring product.
Zero overlaps need not be excluded or regularized. -/
noncomputable section
namespace Release007.Induction.Relative
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator Pointwise
set_option maxHeartbeats 720000
variable {D:Type*} [Fintype D] [DecidableEq D] {A B:Operator D}

theorem law_scaled (a:Spec A) (b:Spec B) (ha:A.PosDef) (hb:B.PosDef)
    (p q:ℝ) (hp:0<p) (hq:0<q) :
    law (scaled a ha p hp) (scaled b hb q hq)=
    (AddMonoidAlgebra.single (Real.log (p/q)) q : AddMonoidAlgebra ℝ ℝ)*(show AddMonoidAlgebra ℝ ℝ from law a b) := by
  change (∑j,∑i,AddMonoidAlgebra.single _ _ : AddMonoidAlgebra ℝ ℝ)=
      AddMonoidAlgebra.single _ _*(∑j,∑i,AddMonoidAlgebra.single (loc a b i j) (weight a b i j))
  simp only [loc_scaled,weight_scaled,Finset.mul_sum,AddMonoidAlgebra.single_mul_single]

end Release007.Induction.Relative
namespace Release007.Graded
open Matrix Induction Induction.Relative
open scoped BigOperators Pointwise ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 750000
variable {I G X Y:Type*} [Fintype X] [Fintype Y] [AddCommGroup G] [DecidableEq G]

def pairPhys (P:Table I X) (a:X→G) (i j:I):AddMonoidAlgebra (AddMonoidAlgebra ℝ ℝ) G:=
  gradeAtoms a (logRatio (P i) (P j)) (P j)

def hspec (H:Flags I G) (i:I) (c:Fin H.count):Spec (H.block i c):= canonical _ (H.faithful i c)
def pairHelper (H:Flags I G) (i j:I):AddMonoidAlgebra (AddMonoidAlgebra ℝ ℝ) G:=
  gradePoly H.grade (fun c=>law (hspec H i c) (hspec H j c))

theorem helper_support (H:Flags I G) (i j:I):(pairHelper H i j).support=flagSupport H.grade := by
  classical
  ext t
  constructor
  · intro h;by_contra hn
    have off(c):H.grade c≠t:=fun he=>hn (Finset.mem_image.mpr ⟨c,Finset.mem_univ _,he⟩)
    exact Finsupp.mem_support_iff.mp h (by simp [pairHelper,gradePoly_coeff,off])
  · intro h
    obtain ⟨c,_,hc⟩:=Finset.mem_image.mp h
    apply Finsupp.mem_support_iff.mpr;intro hz
    have he:=congrArg (test (fun _:ℝ=>1)) hz
    change test _ (gradePoly (R:=AddMonoidAlgebra ℝ ℝ) H.grade (fun c=>law (hspec H i c) (hspec H j c)) t)=test _ 0 at he
    rw [gradePoly_coeff,map_sum,map_zero] at he
    have eq (v:Fin H.count) : test (fun _:ℝ=>1) (if H.grade v=t then law (hspec H i v) (hspec H j v) else 0)=
        if H.grade v=t then traceTable H j v else 0 := by split_ifs <;> simp only [law_mass,traceTable,map_zero]
    simp only [eq] at he
    have nonneg(v:Fin H.count):0≤(if H.grade v=t then traceTable H j v else 0):=by split_ifs <;> first | exact (traceTable_pos H j _).le | exact le_rfl
    have hpos:=Finset.single_le_sum (f:=fun v=>if H.grade v=t then traceTable H j v else 0) (fun v _=>nonneg v) (Finset.mem_univ c)
    dsimp only at hpos
    rw [if_pos hc,he] at hpos
    exact (traceTable_pos H j c).not_ge hpos

def sectorSpec (P:Table I X) (hp:Positive P) (a:X→G) (H:Flags I G) (t:G) (z:Occ a H.grade t) (i:I) :
    Spec (P i z.1.1 • H.block i z.1.2):=scaled (hspec H i z.1.2) (H.faithful i z.1.2) _ (hp i z.1.1)

def sectorLaw (P:Table I X) (hp:Positive P) (a:X→G) (H:Flags I G) (i j:I) (t:G):ℝ→₀ℝ:=
  ∑z:Occ a H.grade t,law (sectorSpec P hp a H t z i) (sectorSpec P hp a H t z j)

theorem law_product (P:Table I X) (hp:Positive P) (a:X→G) (H:Flags I G) (i j:I) (t:G):
    sectorLaw P hp a H i j t=(pairPhys P a i j*pairHelper H i j) t := by
  classical
  unfold sectorLaw sectorSpec pairPhys pairHelper gradeAtoms
  rw [←gradePoly_mul,gradePoly_coeff]
  simp only [law_scaled]
  let g:=fun z:X×Fin H.count=>(AddMonoidAlgebra.single (logRatio (P i) (P j) z.1) (P j z.1):AddMonoidAlgebra ℝ ℝ)*(show AddMonoidAlgebra ℝ ℝ from law (hspec H i z.2) (hspec H j z.2))
  have eq := Finset.sum_subtype_eq_sum_filter (s:=(Finset.univ:Finset (X×Fin H.count))) g (p:=fun z=>a z.1+H.grade z.2=t)
  simpa only [Finset.subtype_univ,Finset.sum_filter,g,logRatio] using eq

theorem vertex_law {r : Type*} [DecidableEq (r → ℤ)] (P:Table I X) (Q:Table I Y) (hp:Positive P) (hq:Positive Q)
    (a : X → r → ℤ) (b : Y → r → ℤ) (H : Flags I (r → ℤ)) (i j : I) {t : r → ℤ}
    (hv:t∈latticeVertices ((pairPhys P a i j-pairPhys Q b i j).support+flagSupport H.grade)):
    sectorLaw P hp a H i j t≠sectorLaw Q hq b H i j t := by
  classical
  rw [law_product,law_product,←sub_ne_zero]
  change ((pairPhys P a i j*pairHelper H i j-pairPhys Q b i j*pairHelper H i j) t)≠0
  rw [←sub_mul]
  apply every_lattice_vertex_detects
  rwa [helper_support]

end Release007.Graded
#print axioms Release007.Graded.vertex_law