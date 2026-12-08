import Release007.AnalyticGradedHinges
/-! # Physical packing of finitely many classical hinge rows -/
noncomputable section
open Set
open scoped BigOperators
namespace Release007.Graded
open Release007.Analytic.Binary
variable {G : Type*} [AddCommGroup G] [DecidableEq G] {H : Flags (Fin 2) G}

structure HingeAtoms (H : Flags (Fin 2) G) where
  size : Fin H.count→ℕ
  row : Fin 2→(c : Fin H.count)→Fin (size c)→ℝ
  pos : ∀i c j,0<row i c j
  mass : ∀i c,(∑j,row i c j)=traceTable H i c

private theorem sum_owner {C : Type*} [Fintype C] [DecidableEq C] (n : C→ℕ) (f : (c : C)→Fin (n c)→ℝ)
    (c : C) : (∑z : (j:C)×Fin (n j),if z.1=c then f z.1 z.2 else 0)=∑i,f c i := by
  classical
  rw [Fintype.sum_sigma]
  rw [Finset.sum_eq_single c]
  · simp
  · intro j _ h;simp [h]
  · simp

def HingeAtoms.pack (A : HingeAtoms H) : TraceRefinement H := by
  classical
  let e := Fintype.equivFin ((c : Fin H.count)×Fin (A.size c))
  let V (i : Fin 2) (z : (c : Fin H.count)×Fin (A.size c)) := A.row i z.1 z.2
  refine ⟨_,fun x=>(e.symm x).1,fun i x=>V i (e.symm x),fun i x=>A.pos _ _ _,?_⟩
  intro i c
  unfold Induction.fiberMass
  calc
    _ = ∑k,if (e.symm k).1=c then V i (e.symm k) else 0 := by
      apply Finset.sum_congr rfl;intro k _; by_cases h : (e.symm k).1=c <;> simp [h]
    _ = ∑z : (c : Fin H.count)×Fin (A.size c),if z.1=c then A.row i z.1 z.2 else 0 :=
      e.symm.sum_comp (fun z=>if z.1=c then V i z else 0)
    _ = _ := (sum_owner A.size (A.row i) c).trans (A.mass i c)

theorem HingeAtoms.pack_hinge (A : HingeAtoms H) (c : Fin H.count) (s : ℝ) :
    A.pack.flagHinge c s=plusTest (A.row 0 c) (A.row 1 c) s := by
  classical
  let e := Fintype.equivFin ((j : Fin H.count)×Fin (A.size j))
  let f (j : Fin H.count) (k : Fin (A.size j)) := max (A.row 0 j k-s*A.row 1 j k) 0
  unfold TraceRefinement.flagHinge
  calc
    _ = ∑k,if (e.symm k).1=c then f (e.symm k).1 (e.symm k).2 else 0 := by
      apply Finset.sum_congr rfl;intro k _;by_cases h : (e.symm k).1=c <;> simp [pack,e,f] at h ⊢ <;> simp [h]
    _ = ∑z : (j : Fin H.count)×Fin (A.size j),if z.1=c then f z.1 z.2 else 0 :=
      e.symm.sum_comp (fun z=>if z.1=c then f z.1 z.2 else 0)
    _ = _ := sum_owner A.size f c

theorem sectorHinge_congr_pos {Z : Type*} [Fintype Z] (T : Table (Fin 2) Z) (ht : Positive T)
    (g : Z→G) {f f' : Fin H.count→ℝ→ℝ} (h : ∀c s,0<s→f c s=f' c s) (t : G) (s : ℝ) (hs : 0<s) :
    sectorHinge T g H f t s=sectorHinge T g H f' t s := by
  unfold sectorHinge
  apply Finset.sum_congr rfl;intro z _
  rw [h _ _ (div_pos hs (div_pos (ht 0 _) (ht 1 _)))]

/-- From the two simultaneous physical pencil inequalities to an actual
heterogeneous classical trace refinement, with one and the same rows in all
chosen grades. The hypotheses involve only the proposed flag functions, not
pre-existing converters. -/
theorem traceRefinement_of_hinge_rows {X Y : Type*} [Fintype X] [Fintype Y]
    (P : Table (Fin 2) X) (Q : Table (Fin 2) Y) (hp : Positive P) (hq : Positive Q)
    (a : X→G) (b : Y→G) (U : Set G) (f : Fin H.count→ℝ→ℝ)
    (rows : ∀c,∃(n:ℕ)(p q:Fin n→ℝ),(∀j,0<p j) ∧ (∀j,0<q j) ∧
       (∑j,p j)=traceTable H 0 c ∧ (∑j,q j)=traceTable H 1 c ∧ ∀s>0,plusTest p q s=f c s)
    (hplus : ∀t∈U,∀s>0,sectorHinge Q b H f t s≤sectorHinge P a H f t s)
    (hminus : ∀t∈U,∀s>0,sectorHinge Q b H f t s+s*sectorBudget Q b H 1 t-sectorBudget Q b H 0 t≤
      sectorHinge P a H f t s+s*sectorBudget P a H 1 t-sectorBudget P a H 0 t) :
    ∃L : TraceRefinement H,∀t∈U,PreservesHinges P Q a b H L t := by
  classical
  choose n p q hpos hqpos hmass hqmass hmatch using rows
  let R (i : Fin 2) (c : Fin H.count) (j : Fin (n c)) := ![p c j,q c j] i
  let F : HingeAtoms H := ⟨n,R,by intro i c j;fin_cases i;exact hpos _ _;exact hqpos _ _,
    by intro i c;fin_cases i;exact hmass _;exact hqmass _⟩
  let L := F.pack
  have eq (c : Fin H.count) (s : ℝ) (hs : 0<s) : L.flagHinge c s=f c s :=
    (F.pack_hinge c s).trans (hmatch c s hs)
  refine ⟨L,?_⟩;intro t ht s hs
  rw [L.plusTest_factor Q hq b t s,L.plusTest_factor P hp a t s,L.minusTest_factor Q hq b t s,
    L.minusTest_factor P hp a t s,sectorHinge_congr_pos Q hq b eq t s hs,sectorHinge_congr_pos P hp a eq t s hs]
  exact ⟨hplus t ht s hs,hminus t ht s hs⟩

#print axioms HingeAtoms.pack
#print axioms HingeAtoms.pack_hinge
#print axioms traceRefinement_of_hinge_rows
end Release007.Graded