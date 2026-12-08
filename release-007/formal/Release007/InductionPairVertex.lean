import Release007.InductionRelativeVertex
import Release007.InductionNeutralSector

/-! The two alternatives at a genuine pair Newton vertex: all row deficits
strict, or all masses tight and both orientations of raw KL strict. -/
noncomputable section
namespace Release007.Graded
open Matrix Induction Induction.Relative Induction.Quadratic
open scoped BigOperators Pointwise ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 800000
variable {I G X Y:Type*} [Fintype X] [Fintype Y] [AddCommGroup G] [DecidableEq G]

def occMass (P:Table I X) (a:X→G) (H:Flags I G) (i:I) (t:G):ℝ:=
  ∑z:Occ a H.grade t,P i z.1.1*traceTable H i z.1.2

theorem pairPhys_reverse (P:Table I X) (hp:Positive P) (a:X→G) (i j:I) (t:G) (v:ℝ):
    pairPhys P a j i t (-v)=Real.exp v*(pairPhys P a i j t v) := by
  classical
  rw [pairPhys,pairPhys,gradeAtoms_coeff,gradeAtoms_coeff,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro x _
  have hl:logRatio (P j) (P i) x= -logRatio (P i) (P j) x := by
    simp only [logRatio,Real.log_div (hp j x).ne' (hp i x).ne',Real.log_div (hp i x).ne' (hp j x).ne'];ring
  rw [hl];simp only [neg_inj]
  split_ifs with h
  · rw [←h.2];simp only [logRatio,Real.exp_log (div_pos (hp i x) (hp j x)),div_mul_cancel₀ _ (hp j x).ne']
  · simp

theorem pairPhys_reverse_support (P:Table I X) (Q:Table I Y) (hp:Positive P) (hq:Positive Q)
    (a:X→G) (b:Y→G) (i j:I):
    (pairPhys P a j i-pairPhys Q b j i).support=(pairPhys P a i j-pairPhys Q b i j).support := by
  classical
  have imp (u v:I) (t:G) (h:pairPhys P a u v t=pairPhys Q b u v t):pairPhys P a v u t=pairPhys Q b v u t := by
    ext x
    have ee:=congrArg (fun l:AddMonoidAlgebra ℝ ℝ=>Real.exp (-x)*l (-x)) h
    simpa only [←pairPhys_reverse P hp a u v,←pairPhys_reverse Q hq b u v,neg_neg] using ee
  ext t
  simp only [Finsupp.mem_support_iff]
  change ((pairPhys P a j i t)-(pairPhys Q b j i t)≠0) ↔ ((pairPhys P a i j t)-(pairPhys Q b i j t)≠0)
  simp only [sub_ne_zero]
  exact not_congr ⟨imp j i t,imp i j t⟩

theorem exact_sector_kl (P:Table I X) (Q:Table I Y) (hp:Positive P) (hq:Positive Q)
    (a:X→G) (b:Y→G) (H:Flags I G) (t:G) (q:quantumSector P Q a b H t) :
    (∀i,occMass Q b H i t<occMass P a H i t) ∨
    ((∀i,occMass P a H i t=occMass Q b H i t) ∧ ∀i j,
      sectorKL Q b H j i t ≤ sectorKL P a H j i t ∧
      (sectorKL P a H j i t=sectorKL Q b H j i t ↔ sectorLaw P hp a H i j t=sectorLaw Q hq b H i j t)) := by
  classical
  let Z:=Occ a H.grade t
  let W:=Occ b H.grade t
  let u:=fun z:Z=>z.1.2
  let v:=fun w:W=>w.1.2
  let p:=fun i (z:Z)=>P i z.1.1
  let d:=fun i (w:W)=>Q i w.1.1
  obtain ⟨r,K,hk,he⟩:=q
  have hd:=heterogeneous_mass_dichotomy H u v p d K hk he (fun i z=>hp i z.1.1)
  rcases hd with ⟨ht,hm⟩|hdef
  · right
    refine ⟨hm,?_⟩
    intro i j
    let U:=fun (i:I) (z:Z)=>p i z • H.block i (u z)
    let V:=fun (i:I) (w:W)=>d i w • H.block i (v w)
    have hu (h:I)(z:Z):(U h z).PosDef :=(H.faithful h (u z)).smul (hp h z.1.1)
    have hv (h:I)(w:W):(V h w).PosDef :=(H.faithful h (v w)).smul (hq h w.1.1)
    have row (h:I)(w:W) : mapped K (U h) w=V h w := by
      change (∑z,∑k,K z w k*((p h z:ℂ) • H.block h (u z))*(K z w k)ᴴ)=(d h w:ℂ) • H.block h (v w)
      simpa only [Matrix.mul_smul,Matrix.smul_mul] using he h w
    exact kl_dpi_and_rigidity K ht (U i) (U j) (V i) (V j) (hu i) (hu j) (hv j) (row i) (row j)
      (fun z=>sectorSpec P hp a H t z i) (fun z=>sectorSpec P hp a H t z j)
      (fun w=>sectorSpec Q hq b H t w i) (fun w=>sectorSpec Q hq b H t w j)
  · exact Or.inl hdef

theorem quantum_pair_vertex {r : Type*} [DecidableEq (r → ℤ)] (P:Table I X) (Q:Table I Y)
    (hp:Positive P) (hq:Positive Q) (a : X → r → ℤ) (b : Y → r → ℤ) (H : Flags I (r → ℤ)) (i j:I) {t : r → ℤ}
    (hv:t∈latticeVertices ((pairPhys P a i j-pairPhys Q b i j).support+flagSupport H.grade))
    (q:quantumSector P Q a b H t):
    (∀k,occMass Q b H k t<occMass P a H k t) ∨ ((∀k,occMass P a H k t=occMass Q b H k t) ∧
      sectorKL Q b H i j t<sectorKL P a H i j t ∧ sectorKL Q b H j i t<sectorKL P a H j i t) := by
  classical
  rcases exact_sector_kl P Q hp hq a b H t q with h|⟨hm,hs⟩
  · exact Or.inl h
  · right;refine ⟨hm,?_,?_⟩
    · apply lt_of_le_of_ne (hs j i).1
      intro eq
      apply vertex_law P Q hp hq a b H j i (t:=t) _ ((hs j i).2.mp eq.symm)
      rwa [pairPhys_reverse_support P Q hp hq a b i j]
    · exact lt_of_le_of_ne (hs i j).1 (fun eq=>vertex_law P Q hp hq a b H i j hv ((hs i j).2.mp eq.symm))

end Release007.Graded
#print axioms Release007.Graded.quantum_pair_vertex