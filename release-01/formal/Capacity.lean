import MatrixCode
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section
namespace ReleaseOne

variable {V : Type*} [Fintype V]

/-- Per-use message counts with any positive block length and finite receiver dimension. -/
def achievableRates (conf : V → V → Prop) : Set ℝ :=
  {x | ∃ n m d : ℕ, 0 < n ∧ x = (m : ℝ) ^ (n : ℝ)⁻¹ ∧
    ∃ (T : Fin m → (Fin n → V) → Matrix (Fin d) (Fin d) ℂ) (ρ : Matrix (Fin d) (Fin d) ℂ),
      MatrixCode (WordConf conf n) m T ρ}

/-- The supremum of the per-use message counts in the finite matrix model.
Including zero gives the empty channel capacity zero. -/
def assistedCapacity (conf : V → V → Prop) : ℝ := sSup (insert 0 (achievableRates conf))

theorem capacity_bound {conf : V → V → Prop} {R : Type*} [Fintype R] {δ : ℝ}
    (f : Features conf R δ) (hδ : 0 < δ) :
    assistedCapacity conf ≤ (Fintype.card R : ℝ) / δ := by
  apply csSup_le ⟨0, Set.mem_insert _ _⟩
  intro x hx
  have hq : 0 ≤ (Fintype.card R : ℝ) / δ := by positivity
  rcases Set.mem_insert_iff.mp hx with rfl | hx
  · exact hq
  obtain ⟨n, m, d, hn, rfl, T, ρ, code⟩ := hx
  have hm := matrix_all_length_bound f hδ code
  exact (Real.rpow_le_rpow (Nat.cast_nonneg m) hm (by positivity : 0 ≤ (n : ℝ)⁻¹)).trans_eq
    (Real.pow_rpow_inv_natCast hq hn.ne')

end ReleaseOne
