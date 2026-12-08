import Release007.AnalyticGibbs
/-! # Data processing and equality bookkeeping for the actual quantum center
A common rectangular CPTP block family acts on every input. Its action on a
faithful reference remains faithful whenever one faithful input tuple is sent
to faithful outputs. Gibbs plus genuine Umegaki DPI proves the full central
moment inequality and exact comparison-by-comparison saturation. -/
noncomputable section
open Matrix Set
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace Release007.Analytic.Center
open Release007.Induction.Relative Release007.Induction.Quadratic
variable {Z W V K : Type*} [Fintype Z] [Fintype W] [Fintype V] [Fintype K]
  {M : Z→Type*} {N : W→Type*} [∀z,Fintype (M z)] [∀w,Fintype (N w)]
  [∀z,DecidableEq (M z)] [∀w,DecidableEq (N w)]

private theorem branch_form (T : KFamily M N V) (A : (z:Z)→Operator (M z)) (w : W) (v : N w→ℂ) :
    star v ⬝ᵥ (mapped T A w *ᵥ v)=
      ∑z,∑j,star ((T z w j)ᴴ *ᵥ v) ⬝ᵥ (A z *ᵥ ((T z w j)ᴴ *ᵥ v)) := by
  simp only [mapped,Matrix.sum_mulVec,dotProduct_sum,Matrix.star_mulVec,
    Matrix.dotProduct_mulVec,Matrix.vecMul_vecMul,Matrix.conjTranspose_conjTranspose]

/-- Faithfulness of a Kraus output depends only on the ranges of its Kraus
maps, not on the choice of faithful input blocks. -/
theorem mapped_faithful_comparison (T : KFamily M N V) (A R : (z:Z)→Operator (M z))
    (hR : ∀z,(R z).PosDef) (w : W) (hA : (mapped T A w).PosDef) : (mapped T R w).PosDef := by
  classical
  apply Matrix.posDef_iff_dotProduct_mulVec.2
  constructor
  · unfold mapped
    apply isSelfAdjoint_sum;intro z _
    apply isSelfAdjoint_sum;intro j _
    exact ((hR z).posSemidef.mul_mul_conjTranspose_same (T z w j)).isHermitian
  · intro v hv
    have reach : ∃z j,(T z w j)ᴴ*ᵥv≠0 := by
      by_contra! h
      have hp:=hA.dotProduct_mulVec_pos hv
      rw [branch_form] at hp
      simp [h] at hp
    obtain ⟨z,j,hz⟩:=reach
    rw [branch_form]
    have non (u v') := (hR u).posSemidef.dotProduct_mulVec_nonneg ((T u w v')ᴴ*ᵥv)
    exact Finset.sum_pos' (fun u _=>Finset.sum_nonneg (fun v' _=>non u v'))
      ⟨z,Finset.mem_univ _,Finset.sum_pos' (fun i _=>non z i) ⟨j,Finset.mem_univ _,(hR z).dotProduct_mulVec_pos hz⟩⟩

theorem central_dpi [Nonempty K] (T : KFamily M N V) (ht : tpFamily T)
    (H : K→(z:Z)→Operator (M z)) (J : K→(w:W)→Operator (N w))
    (hH : ∀i z,(H i z).PosDef) (hJ : ∀i w,(J i w).PosDef)
    (hm : ∀i w,mapped T (H i) w=J i w) (α : K→ℝ) (hα : ∀i,0≤α i) (hs : ∑i,α i=1) :
    let R := fun z=>optimizer (fun i=>H i z) α
    let S := mapped T R
    (∑z,moment (fun i=>H i z) α)≤∑w,moment (fun i=>J i w) α ∧
     ((∑z,moment (fun i=>H i z) α)=∑w,moment (fun i=>J i w) α →
       ∀i,0<α i → (∑z,Graded.rawKL (R z) (H i z))=∑w,Graded.rawKL (S w) (J i w)) := by
  classical
  intro R S
  have hr (z:Z) : (R z).PosDef := optimizer_pos _ _
  have hout (w:W) : (S w).PosDef := by
    let j : K:=Classical.arbitrary K
    apply mapped_faithful_comparison T (H j) R hr w
    rw [hm];exact hJ _ _
  let g (i:K) := (∑z,Graded.rawKL (R z) (H i z))-∑w,Graded.rawKL (S w) (J i w)
  have hg (i : K) : 0≤g i := by
    apply sub_nonneg.2
    exact (kl_dpi_and_rigidity T ht (H i) R (J i) S (hH i) hr hout (hm i) (fun _=>rfl)
      (fun z=>canonical _ (hH i z)) (fun z=>canonical _ (hr z))
      (fun w=>canonical _ (hJ i w)) (fun w=>canonical _ (hout w))).1
  have equal (z:Z) : moment (fun i=>H i z) α=(R z).trace.re-∑i,α i*Graded.rawKL (R z) (H i z) :=
    (gibbs (fun i=>H i z) hs).2.symm
  have le (w:W) : (S w).trace.re-∑i,α i*Graded.rawKL (S w) (J i w)≤moment (fun i=>J i w) α :=
    (gibbs (fun i=>J i w) hs).1 _ (hout w)
  have tr:=congrArg Complex.re (trace_budget T ht R)
  change (∑w,(S w).trace).re=(∑z,(R z).trace).re at tr
  simp only [Complex.re_sum] at tr
  have budget : (∑i,α i*g i)≤(∑w,moment (fun i=>J i w) α)-(∑z,moment (fun i=>H i z) α) := by
    have f:=Finset.sum_le_sum (fun w (_ : w∈Finset.univ)=>le w)
    simp only [Finset.sum_sub_distrib] at f
    simp only [equal,g,mul_sub,Finset.mul_sum,Finset.sum_sub_distrib]
    rw [Finset.sum_comm (f:=fun i z=>α i*Graded.rawKL (R z) (H i z)),
      Finset.sum_comm (f:=fun i w=>α i*Graded.rawKL (S w) (J i w))]
    linarith
  have hn (i:K) : 0≤α i*g i:=mul_nonneg (hα i) (hg i)
  refine ⟨sub_nonneg.1 ((Finset.sum_nonneg (fun i _=>hn i)).trans budget),?_⟩
  intro eq i hi
  have zero : (∑i,α i*g i)=0 := by apply le_antisymm _ (Finset.sum_nonneg (fun i _=>hn i));linarith
  have hi0:α i*g i=0 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _=>hn k)).1 zero i (Finset.mem_univ i)
  exact sub_eq_zero.1 ((mul_eq_zero.1 hi0).resolve_left hi.ne')

#print axioms mapped_faithful_comparison
#print axioms central_dpi
end Release007.Analytic.Center