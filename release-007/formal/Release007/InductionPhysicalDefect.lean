import Release007.InductionEntropySpectator
import Release007.InductionPhysicalPair

/-! Physical support criteria for genuine mass and neutral sectors. -/
noncomputable section
namespace Release007.Graded
open Matrix Induction
open scoped BigOperators Pointwise ComplexOrder MatrixOrder
variable {I X Y G:Type*} [Fintype X] [Fintype Y] [AddCommGroup G] [DecidableEq G]

def rowDef (P:Table I X) (Q:Table I Y) (a:X→G) (b:Y→G) (i:I):AddMonoidAlgebra ℝ G:=gradePoly a (P i)-gradePoly b (Q i)
def pairDef (P:Table I X) (Q:Table I Y) (a:X→G) (b:Y→G) (i j:I):AddMonoidAlgebra (AddMonoidAlgebra ℝ ℝ) G:=pairPhys P a i j-pairPhys Q b i j

theorem occMass_poly (P:Table I X) (a:X→G) (H:Flags I G) (i:I) (t:G):
    occMass P a H i t=(gradePoly a (P i)*gradePoly H.grade (traceTable H i)) t := by
  classical
  rw [←gradePoly_mul,gradePoly_coeff]
  have eq:=Finset.sum_subtype_eq_sum_filter (s:=(Finset.univ:Finset (X×Fin H.count)))
    (fun z=>P i z.1*traceTable H i z.2) (p:=fun z=>a z.1+H.grade z.2=t)
  simpa only [Finset.subtype_univ,Finset.sum_filter,occMass] using eq

theorem mass_vertex {r:Type*} [DecidableEq (r → ℤ)] (P:Table I X) (Q:Table I Y) (hp:Positive P) (hq:Positive Q)
    (a : X → r → ℤ) (b : Y → r → ℤ) (H : Flags I (r → ℤ)) (i:I) {t : r → ℤ}
    (hv:t∈latticeVertices ((rowDef P Q a b i).support+flagSupport H.grade))
    (h:quantumSector P Q a b H t):∀j,occMass Q b H j t<occMass P a H j t := by
  classical
  rcases exact_sector_kl P Q hp hq a b H t h with hh|⟨hm,_⟩
  · exact hh
  · exfalso
    have ne:((rowDef P Q a b i)*gradePoly H.grade (traceTable H i)) t≠0 := by
      apply every_lattice_vertex_detects
      rwa [gradePoly_support_pos H.grade _ (traceTable_pos H i)]
    apply ne
    have he:=sub_eq_zero.mpr (hm i)
    rw [occMass_poly,occMass_poly] at he
    exact (show (rowDef P Q a b i*gradePoly H.grade (traceTable H i)) t=
        (gradePoly a (P i)*gradePoly H.grade (traceTable H i)) t-(gradePoly b (Q i)*gradePoly H.grade (traceTable H i)) t by rw [rowDef,sub_mul];rfl).trans he

theorem atom_of_coeff (P:Table I X) (hp:Positive P) (a:X→G) (i j:I) (g:G) (v:ℝ) :
    fiberMass (fun x:{x:X//a x=g}=>P i x.1) (fun x=>logRatio (P i) (P j) x.1) v =
        Real.exp v*(pairPhys P a i j g v) := by
  classical
  unfold fiberMass
  have eq:=Finset.sum_subtype_eq_sum_filter (s:=(Finset.univ:Finset X))
    (fun x=>if logRatio (P i) (P j) x=v then P i x else 0) (p:=fun x=>a x=g)
  rw [pairPhys,gradeAtoms_coeff,Finset.mul_sum]
  rw [show (∑x:{x:X//a x=g},if logRatio (P i) (P j) x.1=v then P i x.1 else 0)=
        ∑x,if a x=g then (if logRatio (P i) (P j) x=v then P i x else 0) else 0 by
          simpa only [Finset.subtype_univ,Finset.sum_filter] using eq]
  apply Finset.sum_congr rfl;intro x _
  by_cases hg:a x=g <;> by_cases he:logRatio (P i) (P j) x=v <;> simp only [hg,he,if_true,if_false,and_true,true_and,and_false,false_and,mul_zero]
  rw [←he,logRatio,Real.exp_log (div_pos (hp i x) (hp j x)),div_mul_cancel₀ _ (hp j x).ne']

theorem neutral_iff (P:Table I X) (Q:Table I Y) (hp:Positive P) (hq:Positive Q) (a:X→G) (b:Y→G)
    (H:Flags I G) (i j:I) (t:G) :
   AtomsNeutral P Q a b H i j t ↔ t∉(pairDef P Q a b i j).support+flagSupport H.grade := by
  classical
  have eq(c:Fin H.count):(∀v:ℝ,fiberMass (fun x:{x:X//a x=t-H.grade c}=>P i x.1) (fun x=>logRatio (P i) (P j) x.1) v =
        fiberMass (fun y:{y:Y//b y=t-H.grade c}=>Q i y.1) (fun y=>logRatio (Q i) (Q j) y.1) v) ↔
        t-H.grade c∉(pairDef P Q a b i j).support := by
    simp only [atom_of_coeff P hp,atom_of_coeff Q hq,mul_right_inj' (Real.exp_pos _).ne',
      Finsupp.notMem_support_iff]
    change (∀v,((pairPhys P a i j) (t-H.grade c)) v=((pairPhys Q b i j) (t-H.grade c)) v) ↔
      pairPhys P a i j (t-H.grade c)-pairPhys Q b i j (t-H.grade c)=0
    rw [sub_eq_zero];exact ⟨fun h=>Finsupp.ext h,fun h _=>by rw [h]⟩
  constructor
  · intro hn ht
    obtain ⟨v,hv,g,hg,hadd⟩:=Finset.mem_add.mp ht
    obtain ⟨c,_,rfl⟩:=Finset.mem_image.mp hg
    exact (eq c).mp (hn c) ((eq_sub_iff_add_eq.mpr hadd: v=t-H.grade c) ▸ hv)
  · intro hn c
    apply (eq c).mpr
    intro hh
    exact hn (Finset.mem_add.mpr ⟨t-H.grade c,hh,H.grade c,Finset.mem_image.mpr ⟨c,Finset.mem_univ _,rfl⟩,sub_add_cancel ..⟩)

end Release007.Graded
#print axioms Release007.Graded.mass_vertex
#print axioms Release007.Graded.neutral_iff