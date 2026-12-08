import Release007.InductionPhysicalDefect

/-! Strictness survives union of actual Cartesian spectator slices, including
arbitrary faithful *row-dependent* spectator weights and empty component
alphabets. The witness may be chosen separately for each pair. -/
noncomputable section
namespace Release007.Graded
open Induction
open scoped BigOperators Pointwise
set_option maxHeartbeats 750000
variable {I G X Y S:Type*} [Fintype X] [Fintype Y] [Fintype S] [AddCommGroup G] [DecidableEq G]

theorem weighted_dichotomy (M N R:I→S→ℝ) (hr:Positive R)
    (hd:∀s,(∀i,M i s=N i s) ∨ (∀i,N i s<M i s)):
    (∀i,(∑s,R i s*N i s)<∑s,R i s*M i s) ∨ (∀s i,M i s=N i s) := by
  classical
  by_cases h:∀s i,M i s=N i s
  · exact Or.inr h
  · obtain ⟨s,hs⟩:=not_forall.mp h
    obtain ⟨k,hn⟩:=not_forall.mp hs
    have he:∀i,N i s<M i s :=(hd s).resolve_left fun q=>hn (q k)
    left;intro i
    apply Finset.sum_lt_sum
    · intro u _
      exact mul_le_mul_of_nonneg_left ((hd u).elim (fun h=>(h i).ge) (fun h=>(h i).le)) (hr i u).le
    · exact ⟨s,Finset.mem_univ _,mul_lt_mul_of_pos_left (he i) (hr i s)⟩

theorem physical_slice_cases (P:Table I X) (Q:Table I Y) (hp:Positive P) (hq:Positive Q) (a:X→G) (b:Y→G)
    (H:Flags I G) (R:Table I S) (hr:Positive R) (d:S→G) (t:G) (hc:∀s,quantumSector P Q a b H (t-d s)) :
    (∀i,occMass (product Q R) (extGrade b d) H i t<occMass (product P R) (extGrade a d) H i t) ∨
    ((∀s i,occMass P a H i (t-d s)=occMass Q b H i (t-d s)) ∧
     (∀i,occMass (product P R) (extGrade a d) H i t=occMass (product Q R) (extGrade b d) H i t) ∧
     ∀s i j,sectorKL Q b H i j (t-d s) ≤ sectorKL P a H i j (t-d s)) := by
  have h(s):=exact_sector_kl P Q hp hq a b H (t-d s) (hc s)
  have dd:=weighted_dichotomy (fun i s=>occMass P a H i (t-d s)) (fun i s=>occMass Q b H i (t-d s)) R hr
    (fun s=>(h s).elim Or.inr (fun eh=>Or.inl eh.1))
  rcases dd with hh|hh
  · left;simpa only [occMass_spectator] using hh
  · right;refine ⟨hh,fun i=>?_,fun s i j=>?_⟩
    · simp only [occMass_spectator,hh]
    · exact ((h s).resolve_left fun hm=>(hm i).ne (hh s i).symm).2 j i |>.1

theorem strict_spectator_KL (P:Table I X) (Q:Table I Y) (hp:Positive P) (hq:Positive Q) (a:X→G) (b:Y→G)
    (H:Flags I G) (R:Table I S) (hr:Positive R) (d:S→G) (t:G) (i j:I)
    (hm:∀s,occMass P a H i (t-d s)=occMass Q b H i (t-d s))
    (hl:∀s,sectorKL Q b H i j (t-d s)≤sectorKL P a H i j (t-d s))
    (hs:∃s,sectorKL Q b H i j (t-d s)<sectorKL P a H i j (t-d s)) :
    sectorKL (product Q R) (extGrade b d) H i j t<sectorKL (product P R) (extGrade a d) H i j t := by
  rw [sectorKL_spectator Q hq b H R hr d i j t,sectorKL_spectator P hp a H R hr d i j t]
  simp only [hm]
  apply Finset.sum_lt_sum
  · intro s _;exact mul_le_mul_of_nonneg_left (add_le_add_right (hl s) _) (hr i s).le
  · obtain ⟨s,h⟩:=hs;exact ⟨s,Finset.mem_univ _,mul_lt_mul_of_pos_left (add_lt_add_right h _) (hr i s)⟩

theorem padded_pair_vertex {r:Type*} [DecidableEq (r → ℤ)] (P:Table I X) (Q:Table I Y)
    (hp:Positive P) (hq:Positive Q) (a : X → r → ℤ) (b : Y → r → ℤ) (H : Flags I (r → ℤ))
    (R:Table I S) (hr:Positive R) (hn:Normalized R) (d : S → r → ℤ) (t : r → ℤ)
    (hc:∀s,quantumSector P Q a b H (t-d s)) (i j:I)
    (hw:∃s,t-d s∈latticeVertices ((pairDef P Q a b i j).support+flagSupport H.grade)) :
    (∀k,occMass Q b (padFlags H d R hr hn) k t < occMass P a (padFlags H d R hr hn) k t) ∨
      ((∀k,occMass P a (padFlags H d R hr hn) k t=occMass Q b (padFlags H d R hr hn) k t) ∧
       sectorKL Q b (padFlags H d R hr hn) i j t<sectorKL P a (padFlags H d R hr hn) i j t ∧
       sectorKL Q b (padFlags H d R hr hn) j i t<sectorKL P a (padFlags H d R hr hn) j i t) := by
  simp only [occMass_pad,sectorKL_pad]
  obtain ⟨s,hv⟩:=hw
  rcases physical_slice_cases P Q hp hq a b H R hr d t hc with hd|⟨hm,he,hl⟩
  · exact Or.inl hd
  · have v:=quantum_pair_vertex P Q hp hq a b H i j hv (hc s)
    obtain ⟨_,hij,hji⟩:=v.resolve_left fun h=>(h i).ne (hm s i).symm
    exact Or.inr ⟨he,strict_spectator_KL P Q hp hq a b H R hr d t i j (fun v=>hm v i) (fun v=>hl v i j) ⟨s,hij⟩,
      strict_spectator_KL P Q hp hq a b H R hr d t j i (fun v=>hm v j) (fun v=>hl v j i) ⟨s,hji⟩⟩

theorem padded_mass_vertex {r:Type*} [DecidableEq (r → ℤ)] (P:Table I X) (Q:Table I Y)
    (hp:Positive P) (hq:Positive Q) (a : X → r → ℤ) (b : Y → r → ℤ) (H : Flags I (r → ℤ))
    (R:Table I S) (hr:Positive R) (hn:Normalized R) (d : S → r → ℤ) (t : r → ℤ)
    (hc:∀s,quantumSector P Q a b H (t-d s)) (i:I)
    (hw:∃s,t-d s∈latticeVertices ((rowDef P Q a b i).support+flagSupport H.grade)) :
    ∀k,occMass Q b (padFlags H d R hr hn) k t<occMass P a (padFlags H d R hr hn) k t := by
  simp only [occMass_pad]
  obtain ⟨s,hv⟩:=hw
  rcases physical_slice_cases P Q hp hq a b H R hr d t hc with hd|⟨hm,_,_⟩
  · exact hd
  · exact False.elim ((mass_vertex P Q hp hq a b H i hv (hc s) i).ne (hm s i).symm)

end Release007.Graded
#print axioms Release007.Graded.padded_pair_vertex