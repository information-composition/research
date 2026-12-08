import Release007.HarmonicCells
import Release007.HarmonicScaledSchur
import Release007.InductionFaceChannel
/-! # Concrete exhaustive irreducible decomposition of a faithful finite Hermitian tuple -/
noncomputable section
open Matrix
open scoped Matrix ComplexOrder BigOperators
namespace Release007.Harmonic
universe v
variable {J : Type v}

abbrev compress {D E : Type*} [Fintype D] (U : Matrix D E ℂ) (P : J → Operator D) :
    J → Operator E := fun j => Uᴴ*P j*U

/-- A proof-relevant orthogonal irreducible decomposition. Invariance is for
the actual original tuple, not independent eigenspaces for each generator. -/
inductive IrredTree : (n : ℕ) → (J → Operator (Fin n)) → Type v
  | leaf {n P} (hn : 0<n) (hirr : Analytic.Schur.Irreducible P) : IrredTree n P
  | node {n P r m} (hr : 0<r) (hm : 0<m) (hs : r<n) (ht : m<n)
      (U : Matrix (Fin n) (Fin r) ℂ) (V : Matrix (Fin n) (Fin m) ℂ)
      (hU : Uᴴ*U=1) (hV : Vᴴ*V=1) (ho : Uᴴ*V=0) (hpartition : U*Uᴴ + V*Vᴴ = 1)
      (hintU : ∀ j, P j*U = U*compress U P j) (hintV : ∀ j, P j*V=V*compress V P j)
      (left : IrredTree r (compress U P)) (right : IrredTree m (compress V P)) : IrredTree n P

theorem irreducible_tree_exists (n : ℕ) : ∀ (hn : 0<n) (P : J → Operator (Fin n)),
    (∀ j,(P j).PosDef) → Nonempty (IrredTree n P) := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn P hP
    by_cases htr : Analytic.Schur.Irreducible P
    · exact ⟨.leaf hn htr⟩
    · unfold Analytic.Schur.Irreducible at htr
      push_neg at htr
      obtain ⟨W,hind,hneboth⟩ := htr
      obtain ⟨hbot,htop⟩ := hneboth
      obtain ⟨r,hr,U,hU,hR,hrc⟩ := orthogonal_suffix W hbot
      obtain ⟨m,hm,hl,V,hV,hK,ho,hpart⟩ := hrc.resolve_left htop
      have hrlt := Submodule.finrank_lt htop
      rw [← hR,LinearMap.finrank_range_of_inj (Release007.Induction.isoFrame_injective hU)] at hrlt
      have hs : r<n := by simpa using hrlt
      have ht : m<n := by simpa using hl
      have hiU (j : J) : U*compress U P j=P j*U := by
        apply Release007.Induction.frame_intertwines U (P j) hU
        intro x hx
        rw [hR] at hx ⊢
        exact hind j x hx
      have hiV (j : J) : V*compress V P j=P j*V := by
        apply Release007.Induction.frame_intertwines V (P j) hV
        intro x hx
        rw [hK] at hx ⊢
        change Uᴴ *ᵥ (P j *ᵥ x)=0
        have ha := congrArg Matrix.conjTranspose (hiU j)
        simp only [Matrix.conjTranspose_mul,(hP j).isHermitian.eq] at ha
        rw [Matrix.mulVec_mulVec,←ha,←Matrix.mulVec_mulVec,show Uᴴ *ᵥ x=0 from hx,Matrix.mulVec_zero]
      obtain ⟨l⟩ := ih r hs hr _ (fun j => (hP j).conjTranspose_mul_mul_same (Release007.Induction.isoFrame_injective hU))
      obtain ⟨r'⟩ := ih m ht hm _ (fun j => (hP j).conjTranspose_mul_mul_same (Release007.Induction.isoFrame_injective hV))
      exact ⟨.node hr hm hs ht U V hU hV ho hpart (fun j => (hiU j).symm) (fun j => (hiV j).symm) l r'⟩

end Release007.Harmonic
