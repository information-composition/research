import Release007.InductionSpectator
import Mathlib.Data.Fintype.BigOperators

/-! Real Kraus assembly, not an informal tensor-product assertion: for each fixed
spectator label a different sector and finite Kraus list are allowed. Their
disjoint union gives one valid finite TNI channel while keeping the spectator. -/
noncomputable section
namespace Release007.Graded
open Matrix
open scoped ComplexOrder BigOperators Pointwise

variable {I G Z W S X Y : Type*}

theorem rawCP_of_finite_index {V : Type*} [Fintype V] [Fintype Z] [Fintype W] (H : Flags I G)
    (src : Z → Fin H.count) (dst : W → Fin H.count) (p : Table I Z) (q : Table I W)
    (K : (z:Z)→(w:W)→ V → Matrix (Fin (H.dim (dst w))) (Fin (H.dim (src z))) ℂ)
    (ht : ∀ z,((1:Operator (Fin (H.dim (src z))))-(∑w,∑j,(K z w j)ᴴ*K z w j)).PosSemidef)
    (he : ∀ i w,(∑z,∑j,(p i z:ℂ) • (K z w j*H.block i (src z)*(K z w j)ᴴ)) =
      (q i w:ℂ) • H.block i (dst w)) :
    HasRawCP H src dst p q := by
  let e := (Fintype.equivFin V).symm
  refine ⟨_,fun z w j => K z w (e j),?_,?_⟩
  · intro z
    have hr (w : W) := e.sum_comp (fun j => (K z w j)ᴴ*K z w j)
    change (1-(∑w, ∑j,(K z w (e j))ᴴ*K z w (e j))).PosSemidef
    simpa only [hr] using ht z
  · intro i w
    have hr (z : Z) := e.sum_comp (fun j => (p i z:ℂ) • (K z w j*H.block i (src z)*(K z w j)ᴴ))
    simpa only [hr] using he i w

theorem rawCP_reindex {Z' W' : Type*} [Fintype Z] [Fintype W] [Fintype Z'] [Fintype W']
    (H : Flags I G) (src : Z → Fin H.count) (dst : W → Fin H.count)
    (p : Table I Z) (q : Table I W) (h : HasRawCP H src dst p q) (e : Z' ≃ Z) (f : W' ≃ W) :
    HasRawCP H (fun z => src (e z)) (fun w => dst (f w))
      (fun i z => p i (e z)) (fun i w => q i (f w)) := by
  obtain ⟨r,K,ht,he⟩ := h
  refine ⟨r,fun z w j => K (e z) (f w) j,?_,?_⟩
  · intro z
    have hh := f.sum_comp (fun w => ∑ j,(K (e z) w j)ᴴ*K (e z) w j)
    change (1-(∑ w,∑ j,(K (e z) (f w) j)ᴴ*K (e z) (f w) j)).PosSemidef
    rw [hh]
    exact ht (e z)
  · intro i w
    exact (e.sum_comp (fun z => ∑ j,(p i z:ℂ) • (K z (f w) j*H.block i (src z)*(K z (f w) j)ᴴ))).trans
      (he i (f w))

section
variable [DecidableEq S] [Fintype S] {A B : S → Type*} [∀ s,Fintype (A s)] [∀ s,Fintype (B s)]

private def spectralGuard (H : Flags I G) (src : (t:S)→ A t→Fin H.count) (dst : (t:S)→B t→Fin H.count)
    (r : S → ℕ) (K : (t:S) → HKraus H (src t) (dst t) (r t))
    (s : S) (z : A s) (t : S) (w : B t) (u : S) (j : Fin (r u)) :
    Matrix (Fin (H.dim (dst t w))) (Fin (H.dim (src s z))) ℂ :=
  if h : t = s then
    if h' : u=s then by subst t; subst u; exact K s z w j
    else 0
  else 0

/-- Actual disjoint-sum homogeneous CP TNI channel. The union can retain each
raw row's arbitrary spectator scalar; the branch count is explicitly finite. -/
theorem rawCP_spectator (H : Flags I G) (src : (t:S)→A t→Fin H.count) (dst : (t:S)→B t→Fin H.count)
    (p : (t:S)→Table I (A t)) (q : (t:S)→Table I (B t)) (V : Table I S)
    (hc : ∀ t,HasRawCP H (src t) (dst t) (p t) (q t)) :
    HasRawCP H (fun z : Sigma A => src z.1 z.2) (fun w : Sigma B => dst w.1 w.2)
      (fun i (z : Sigma A) => p z.1 i z.2 * V i z.1)
      (fun i (w : Sigma B) => q w.1 i w.2 * V i w.1) := by
  classical
  choose r K htp hret using hc
  let op := spectralGuard H src dst r K
  let K' := fun (z : Sigma A) (w : Sigma B) (j : (Σ t,Fin (r t))) =>
    op z.1 z.2 w.1 w.2 j.1 j.2
  apply rawCP_of_finite_index _ _ _ _ _ K'
  · rintro ⟨s,z⟩
    rw [Fintype.sum_sigma,Finset.sum_eq_single s]
    · have hcut (w : B s) :
          (∑ j : (Σ u,Fin (r u)),(K' ⟨s,z⟩ ⟨s,w⟩ j)ᴴ*K' ⟨s,z⟩ ⟨s,w⟩ j) =
            ∑ j,(K s z w j)ᴴ*K s z w j := by
        rw [Fintype.sum_sigma,Finset.sum_eq_single s]
        · simp [K',op,spectralGuard]
        · intro u _ hu
          simp [K',op,spectralGuard,hu]
        · simp
      simp_rw [hcut]
      exact htp s z
    · intro t _ ht
      simp [K',op,spectralGuard,ht]
    · simp
  · intro i w
    obtain ⟨s,w⟩ := w
    rw [Fintype.sum_sigma,Finset.sum_eq_single s]
    · have hcut (z : A s) :
          (∑ j : (Σ u,Fin (r u)),((p s i z * V i s : ℝ):ℂ) •
            (K' ⟨s,z⟩ ⟨s,w⟩ j*H.block i (src s z)*(K' ⟨s,z⟩ ⟨s,w⟩ j)ᴴ)) =
          ∑ j,((p s i z * V i s : ℝ):ℂ) • (K s z w j*H.block i (src s z)*(K s z w j)ᴴ) := by
        rw [Fintype.sum_sigma,Finset.sum_eq_single s]
        · simp [K',op,spectralGuard]
        · intro u _ hu
          simp [K',op,spectralGuard,hu]
        · simp
      simp_rw [hcut]
      have hh := congrArg (fun M : Operator (Fin (H.dim (dst s w))) => (V i s:ℂ) • M) (hret s i w)
      simpa only [Finset.smul_sum,smul_smul,Complex.ofReal_mul,mul_comm (V i s:ℂ)] using hh
    · intro t _ ht
      simp [K',op,spectralGuard,Ne.symm ht]
    · simp
end

variable [AddCommGroup G] [DecidableEq G] [Fintype X] [Fintype Y] [DecidableEq S] [Fintype S]

/-- Physical spectator tensoring on one selected grade, using the real CP data on
every residual grade; all original helper flags and matrices stay unchanged. -/
theorem quantum_spectator (P : Table I X) (Q : Table I Y) (a : X → G) (b : Y → G)
    (H : Flags I G) (d : S → G) (W : Table I S) (t : G)
    (hc : ∀ s,quantumSector P Q a b H (t-d s)) :
    quantumSector (product P W) (product Q W)
      (fun z : X × S => a z.1+d z.2) (fun z : Y × S => b z.1+d z.2) H t := by
  classical
  let src := fun (s : S) (z : Occ a H.grade (t-d s)) => z.1.2
  let dst := fun (s : S) (w : Occ b H.grade (t-d s)) => w.1.2
  let p := fun (s : S) i (z : Occ a H.grade (t-d s)) => P i z.1.1
  let q := fun (s : S) i (w : Occ b H.grade (t-d s)) => Q i w.1.1
  have h := rawCP_spectator H src dst p q W hc
  exact rawCP_reindex _ _ _ _ _ h (spectatorOcc a H.grade d t) (spectatorOcc b H.grade d t)

theorem quantum_spectator_erosion (P : Table I X) (Q : Table I Y) (a : X → G) (b : Y → G)
    (H : Flags I G) (d : S → G) (W : Table I S) (U : Set G)
    (hc : ∀ t∈U,quantumSector P Q a b H t) :
    ∀ t∈Induction.erosion U (flagSupport d), quantumSector (product P W) (product Q W)
      (fun z : X × S => a z.1+d z.2) (fun z : Y × S => b z.1+d z.2) H t := by
  intro t ht
  apply quantum_spectator
  intro s
  exact hc _ (ht _ (Finset.mem_image.mpr ⟨s,Finset.mem_univ _,rfl⟩))

end Release007.Graded
#print axioms Release007.Graded.quantum_spectator_erosion