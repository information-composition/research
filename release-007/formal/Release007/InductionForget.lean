import Release007.InductionQuantumSpectator
import Release007.InductionPadFlags

/-! Forget auxiliary conserved grades (§§7.1,7.3). A coarse sector is partitioned
into its *actual* fine Cartesian sectors, including mismatched source/target
occupancy. Gluing the actual Kraus or stochastic maps introduces no new
physical/flag pairing and does not require injectivity of the grade projection. -/
noncomputable section
namespace Release007.Graded
open Matrix
open scoped BigOperators Pointwise ComplexOrder

variable {I X Y F A G : Type*} [Fintype X] [Fintype Y] [Fintype F]
  [AddCommGroup A] [DecidableEq A] [AddCommGroup G] [DecidableEq G]

def Flags.regrade (H : Flags I A) (φ : A →+ G) : Flags I G where
  count := H.count
  dim := H.dim
  dim_pos := H.dim_pos
  grade c := φ (H.grade c)
  block := H.block
  faithful := H.faithful
  normalized := H.normalized

abbrev FineAt (D : Finset A) (φ : A→+G) (t : G) := {v : A // v∈D.filter (fun y=>φ y=t)}

def fineOcc (a : X→A) (g : F→A) (φ : A→+G) (t : G) (D : Finset A)
    (hh : ∀x f,a x+g f∈D) :
    Occ (φ ∘ a) (φ ∘ g) t ≃ (Σ v:FineAt D φ t,Occ a g v.1) where
  toFun z := ⟨⟨a z.1.1+g z.1.2,Finset.mem_filter.mpr ⟨hh _ _,(map_add φ _ _).trans z.property⟩⟩,⟨z.1,rfl⟩⟩
  invFun z := ⟨z.2.val,by
    change φ (a z.2.val.1)+φ (g z.2.val.2)=t
    rw [←map_add,z.2.property,(Finset.mem_filter.mp z.1.property).2]⟩
  left_inv z := rfl
  right_inv z := by
    obtain ⟨⟨v,hv⟩,⟨y,hy⟩⟩ := z
    change a y.1+g y.2=v at hy
    subst v
    rfl

private def actualTotals (a : X→A) (b : Y→A) (g : F→A) :=
  (flagSupport a+flagSupport g) ∪ (flagSupport b+flagSupport g)

private theorem member_flagSupport {V : Type*} [Fintype V] (v : V→A) (j : V) : v j∈flagSupport v :=
  Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩

private theorem sums_in_totals (a : X→A) (b : Y→A) (g : F→A) :
    (∀x f,a x+g f∈actualTotals a b g) ∧ (∀y f,b y+g f∈actualTotals a b g) := by
  exact ⟨fun x f=>Finset.mem_union_left _ (Finset.mem_add.mpr ⟨_,member_flagSupport a x,_,member_flagSupport g f,rfl⟩),
    fun y f=>Finset.mem_union_right _ (Finset.mem_add.mpr ⟨_,member_flagSupport b y,_,member_flagSupport g f,rfl⟩)⟩

/-- A genuine common kernel is assembled from independent fine kernels. No
map is needed on a fine sector projecting to a *different* coarse total. -/
theorem classical_forget_grade (P : Table I X) (Q : Table I Y) (a : X→A) (b : Y→A)
    (g : F→A) (R : Table I F) (φ : A→+G) (t : G)
    (hall : ∀v,φ v=t→classicalSector P Q a b g R v) :
    classicalSector P Q (φ ∘ a) (φ ∘ b) (φ ∘ g) R t := by
  classical
  let D := actualTotals a b g
  let S := FineAt D φ t
  letI : Fintype S := inferInstanceAs (Fintype (FineAt D φ t))
  let e := fineOcc a g φ t D (sums_in_totals a b g).1
  let f := fineOcc b g φ t D (sums_in_totals a b g).2
  have hc (s:S) := hall s.val (Finset.mem_filter.mp s.property).2
  choose K hK he using hc
  let p := fun (s:S) i (z:Occ a g s.1) => P i z.1.1*R i z.1.2
  let q := fun (s:S) i (w:Occ b g s.1) => Q i w.1.1*R i w.1.2
  have hs := spectatorKernel_cap K hK
  have hE := spectatorKernel_exact p q (fun _ _=>1) K he
  let T := fun z w => spectatorKernel K (e z) (f w)
  refine ⟨T,⟨fun z w => hs.1 _ _,fun z => (f.sum_comp _).le.trans (hs.2 _)⟩,fun i w => ?_⟩
  let m := fun z : Σ s:S,Occ a g s.1 => p z.1 i z.2*spectatorKernel K z (f w)
  calc
    _ = ∑ z,m (e z) := rfl
    _ = ∑ z,m z := e.sum_comp m
    _ = q (f w).1 i (f w).2 := by simpa only [m,one_mul] using hE i (f w)
    _ = _ := rfl

/-- The same coarsening assembles actual original quantum flag matrices and
rectangular Kraus families, without equating independent fine branch counts. -/
theorem quantum_forget_grade (P : Table I X) (Q : Table I Y) (a : X→A) (b : Y→A)
    (H : Flags I A) (φ : A→+G) (t : G)
    (hall : ∀v,φ v=t→quantumSector P Q a b H v) :
    quantumSector P Q (φ ∘ a) (φ ∘ b) (H.regrade φ) t := by
  classical
  let D := actualTotals a b H.grade
  let S := FineAt D φ t
  letI : Fintype S := inferInstanceAs (Fintype (FineAt D φ t))
  let e := fineOcc a H.grade φ t D (sums_in_totals a b H.grade).1
  let f := fineOcc b H.grade φ t D (sums_in_totals a b H.grade).2
  let src := fun (s:S) (z:Occ a H.grade s.1) => z.val.2
  let dst := fun (s:S) (w:Occ b H.grade s.1) => w.val.2
  let p := fun (s:S) i (z:Occ a H.grade s.1) => P i z.1.1
  let q := fun (s:S) i (w:Occ b H.grade s.1) => Q i w.1.1
  have hc (s:S) := hall s.val (Finset.mem_filter.mp s.property).2
  have hh := rawCP_spectator H src dst p q (fun _ _=>1) hc
  simp only [mul_one] at hh
  exact rawCP_reindex _ _ _ _ _ hh e f

end Release007.Graded
#print axioms Release007.Graded.classical_forget_grade
#print axioms Release007.Graded.quantum_forget_grade