import Release007.InductionFirstPadding

/-! Section 7.2 and final physical sector signatures in Section 7.4.
Physical defect participation is tested before the spectators are adjoined,
whereas every entropy and mass in the conclusion is the actual large sector. -/
noncomputable section
namespace Release007.Graded
open Induction
open scoped BigOperators Pointwise
set_option maxHeartbeats 600000
variable {I X Y G S:Type*} [Fintype X] [Fintype Y] [Fintype S] [AddCommGroup G] [DecidableEq G]

theorem participating_slice (A C:Finset G) (d:S→G) (t:G) :
    t∈A+(C+flagSupport d) ↔ ∃s,t-d s∈A+C := by
  classical
  rw [←add_assoc]
  constructor
  · intro h
    obtain ⟨v,hv,g,hg,he⟩:=Finset.mem_add.mp h
    obtain ⟨s,_,rfl⟩:=Finset.mem_image.mp hg
    exact ⟨s,(eq_sub_iff_add_eq.mpr he:v=t-d s) ▸ hv⟩
  · rintro ⟨s,hs⟩
    exact Finset.mem_add.mpr ⟨t-d s,hs,d s,Finset.mem_image.mpr ⟨s,Finset.mem_univ _,rfl⟩,sub_add_cancel ..⟩

theorem Signatures.pad (P:Table I X) (Q:Table I Y) (hp:Positive P) (hq:Positive Q) (a:X→G) (b:Y→G)
    (H:Flags I G) (U:Set G) (h:Signatures P Q a b H U)
    (d:S→G) (R:Table I S) (hr:Positive R) (hn:Normalized R):
    Signatures P Q a b (padFlags H d R hr hn) (erosion U (flagSupport d)) := by
  classical
  have hs(t:G)(ht:t∈erosion U (flagSupport d))(s:S):t-d s∈U:=ht _ (Finset.mem_image.mpr ⟨s,Finset.mem_univ _,rfl⟩)
  refine ⟨padFlags_channel P Q a b H d R hr hn U h.raw,?_,?_⟩
  · intro t ht i hm
    rw [padFlags_support,participating_slice] at hm
    obtain ⟨s,hocc⟩:=hm
    have dd:=h.mass _ (hs t ht s) i hocc
    rcases physical_slice_cases P Q hp hq a b H R hr d t (fun s=>h.raw _ (hs t ht s)) with all|⟨hm,_,_⟩
    · simpa only [AllDeficit,occMass_pad] using all
    · exact False.elim ((dd i).ne (hm s i).symm)
  · intro t ht i j hm
    rw [padFlags_support,participating_slice] at hm
    obtain ⟨s,hocc⟩:=hm
    have dd:=h.pair _ (hs t ht s) i j hocc
    rcases physical_slice_cases P Q hp hq a b H R hr d t (fun s=>h.raw _ (hs t ht s)) with all|⟨hm,he,hl⟩
    · exact Or.inl (by simpa only [AllDeficit,occMass_pad] using all)
    · have v:=dd.resolve_left fun hd=>(hd i).ne (hm s i).symm
      right;refine ⟨by simpa only [TightSector,occMass_pad] using he,?_,?_⟩
      · simpa only [sectorKL_pad] using strict_spectator_KL P Q hp hq a b H R hr d t i j (fun k=>hm k i) (fun k=>hl k i j) ⟨s,v.2.1⟩
      · simpa only [sectorKL_pad] using strict_spectator_KL P Q hp hq a b H R hr d t j i (fun k=>hm k j) (fun k=>hl k j i) ⟨s,v.2.2⟩

theorem final_quantum_signature (P:Table I X) (Q:Table I Y) (hp:Positive P) (hq:Positive Q) (a:X→G) (b:Y→G)
    (H:Flags I G) (U:Set G) (h:Signatures P Q a b H U) (d:S→G) (R:Table I S) (hr:Positive R) (hn:Normalized R)
    (t:G) (ht:t∈erosion U (flagSupport d))
    (hm:∀i j:I,i≠j→t∈(pairDef P Q a b i j).support+(flagSupport H.grade+flagSupport d)) :
    quantumSector (product P R) (product Q R) (extGrade a d) (extGrade b d) H t ∧
    (AllDeficit (product P R) (product Q R) (extGrade a d) (extGrade b d) H t ∨
      (TightSector (product P R) (product Q R) (extGrade a d) (extGrade b d) H t ∧
       ∀i j:I,i≠j→StrictPair (product P R) (product Q R) (extGrade a d) (extGrade b d) H i j t)) := by
  classical
  refine ⟨quantum_spectator_erosion P Q a b H d R U h.raw t ht,?_⟩
  let H':=padFlags H d R hr hn
  have th:=h.pad P Q hp hq a b H U d R hr hn
  rcases exact_sector_kl (product P R) (product Q R) (fun i z=>mul_pos (hp i _) (hr i _)) (fun i z=>mul_pos (hq i _) (hr i _))
      (extGrade a d) (extGrade b d) H t (quantum_spectator_erosion P Q a b H d R U h.raw t ht) with all|⟨htight,_⟩
  · exact Or.inl all
  · right;refine ⟨htight,?_⟩;intro i j hij
    have hc:=th.pair t ht i j (by rw [padFlags_support];exact hm i j hij)
    have hh:=hc.resolve_left fun hd=>(hd i).ne (by simpa only [occMass_pad] using (htight i).symm)
    simpa only [StrictPair,sectorKL_pad] using hh.2

end Release007.Graded
#print axioms Release007.Graded.final_quantum_signature