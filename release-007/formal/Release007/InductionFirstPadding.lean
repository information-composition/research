import Release007.InductionStrictSlices

/-! Section 6.3(a,b). One positive, finite and state-independent dummy works
simultaneously on every eroded selected grade and every physical row/pair. A
caller may include arbitrary further finite active-set defects in the SAME
Newton padding, as needed by the directional height construction. -/
noncomputable section
namespace Release007.Graded
open Induction
open scoped BigOperators Pointwise
set_option maxHeartbeats 650000
variable {I X Y G J:Type*} [Fintype X] [Fintype Y] [AddCommGroup G] [DecidableEq G]

def AllDeficit (P:Table I X) (Q:Table I Y) (a:X→G) (b:Y→G) (H:Flags I G) (t:G):Prop:=
  ∀i,occMass Q b H i t<occMass P a H i t
def TightSector (P:Table I X) (Q:Table I Y) (a:X→G) (b:Y→G) (H:Flags I G) (t:G):Prop:=
  ∀i,occMass P a H i t=occMass Q b H i t
def StrictPair (P:Table I X) (Q:Table I Y) (a:X→G) (b:Y→G) (H:Flags I G) (i j:I) (t:G):Prop:=
  sectorKL Q b H i j t<sectorKL P a H i j t ∧ sectorKL Q b H j i t<sectorKL P a H j i t
structure Signatures (P:Table I X) (Q:Table I Y) (a:X→G) (b:Y→G) (H:Flags I G) (U:Set G) : Prop where
  raw:∀t∈U,quantumSector P Q a b H t
  mass:∀t∈U,∀i,t∈(rowDef P Q a b i).support+flagSupport H.grade→AllDeficit P Q a b H t
  pair:∀t∈U,∀i j,t∈(pairDef P Q a b i j).support+flagSupport H.grade→
    AllDeficit P Q a b H t ∨ (TightSector P Q a b H t ∧ StrictPair P Q a b H i j t)

def uniformDummy (I:Type*) (S:Finset G) : Table I {s:G//s∈S}:=fun _ _=>1/(S.card:ℝ)

theorem uniformDummy_pos (S:Finset G) (hs:S.Nonempty):Positive (uniformDummy I S) := by
  intro i s;exact one_div_pos.mpr (by exact_mod_cast Finset.card_pos.mpr hs)
theorem uniformDummy_norm (S:Finset G) (hs:S.Nonempty):Normalized (uniformDummy I S) := by
  intro i;have hne:(S.card:ℝ)≠0:=by exact_mod_cast (Finset.card_pos.mpr hs).ne'
  simp [uniformDummy,Fintype.card_coe,Finset.card_ne_zero.mpr hs,hne]

theorem carrier_support (S:Finset G) : flagSupport (fun s:{s:G//s∈S}=>s.1)=S := by
  ext g;simp [flagSupport]

def uniformPad (H:Flags I G) (S:Finset G) (hs:S.Nonempty):Flags I G:=
  padFlags H (fun s:{s:G//s∈S}=>s.1) (uniformDummy I S) (uniformDummy_pos S hs) (uniformDummy_norm S hs)

theorem uniformPad_support (H:Flags I G) (S:Finset G) (hs:S.Nonempty):flagSupport (uniformPad H S hs).grade=flagSupport H.grade+S := by
  rw [uniformPad,padFlags_support,carrier_support]

theorem chosen_pad_signatures {r:Type*} [DecidableEq (r → ℤ)] (P:Table I X) (Q:Table I Y)
    (hp:Positive P) (hq:Positive Q) (a : X → r → ℤ) (b : Y → r → ℤ) (H : Flags I (r → ℤ)) (U : Set (r → ℤ))
    (h:∀t∈U,quantumSector P Q a b H t) (S:Finset (r → ℤ)) (hs:S.Nonempty)
    (hm:∀i,((rowDef P Q a b i).support+flagSupport H.grade)+S ⊆ latticeVertices ((rowDef P Q a b i).support+flagSupport H.grade)+S)
    (hpair:∀i j,((pairDef P Q a b i j).support+flagSupport H.grade)+S ⊆ latticeVertices ((pairDef P Q a b i j).support+flagSupport H.grade)+S) :
    Signatures P Q a b (uniformPad H S hs) (erosion U S) := by
  classical
  let W:=uniformDummy I S
  let d:=fun s:{s:(r → ℤ)//s∈S}=>s.1
  have sp:flagSupport d=S:=carrier_support S
  have hc(t : r → ℤ)(ht:t∈erosion U S)(s:{s:(r → ℤ)//s∈S}) : quantumSector P Q a b H (t-d s):=h _ (ht _ s.2)
  refine ⟨?_,?_,?_⟩
  · simpa only [uniformPad,sp,carrier_support] using padFlags_channel P Q a b H d W (uniformDummy_pos S hs) (uniformDummy_norm S hs) U h
  · intro t ht i hi
    rw [uniformPad_support,←add_assoc] at hi
    obtain ⟨v,hv,_,s,hs1,he⟩:=valid_vertex_after_padding (hm i) ht hi
    apply padded_mass_vertex P Q hp hq a b H W (uniformDummy_pos S hs) (uniformDummy_norm S hs) d t (hc t ht) i
    exact ⟨⟨s,hs1⟩,(eq_sub_iff_add_eq.mpr he:v=t-s) ▸ hv⟩
  · intro t ht i j hi
    rw [uniformPad_support,←add_assoc] at hi
    obtain ⟨v,hv,_,s,hs1,he⟩:=valid_vertex_after_padding (hpair i j) ht hi
    apply padded_pair_vertex P Q hp hq a b H W (uniformDummy_pos S hs) (uniformDummy_norm S hs) d t (hc t ht) i j
    exact ⟨⟨s,hs1⟩,(eq_sub_iff_add_eq.mpr he:v=t-s) ▸ hv⟩

theorem exists_first_padding [Fintype I] [Fintype J] {r:Type*} [DecidableEq (r → ℤ)] (P:Table I X) (Q:Table I Y)
    (hp:Positive P) (hq:Positive Q) (a : X → r → ℤ) (b : Y → r → ℤ) (H : Flags I (r → ℤ)) (U : Set (r → ℤ))
    (h:∀t∈U,quantumSector P Q a b H t) (L:J→Finset (r → ℤ)) :
    ∃(S:Finset (r → ℤ)) (hs:S.Nonempty),Signatures P Q a b (uniformPad H S hs) (erosion U S) ∧
    ∀j,(L j+flagSupport H.grade)+S⊆latticeVertices (L j+flagSupport H.grade)+S := by
  classical
  let A : I ⊕ (I×I) ⊕ J → Finset (r → ℤ) := Sum.elim (fun i=>(rowDef P Q a b i).support)
      (Sum.elim (fun ij=>(pairDef P Q a b ij.1 ij.2).support) L)
  obtain ⟨S,hs,hS⟩:=simultaneous_newton_vertex_padding Finset.univ A (flagSupport H.grade)
  exact ⟨S,hs,chosen_pad_signatures P Q hp hq a b H U h S hs (fun i=>hS (.inl i) (Finset.mem_univ _))
      (fun i j=>hS (.inr (.inl (i,j))) (Finset.mem_univ _)),fun l=>hS (.inr (.inr l)) (Finset.mem_univ _)⟩

end Release007.Graded
#print axioms Release007.Graded.exists_first_padding