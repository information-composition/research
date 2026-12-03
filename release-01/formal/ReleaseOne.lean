import Capacity
import QuadricFeatures
import QuadricTheta

/-! A strict capacity gap on the concrete 112-vertex graph. -/
noncomputable section
namespace ReleaseOne

/-- Every joint finite-dimensional code obeys the bound at every block length. -/
theorem quadric_message_bound {n m : ℕ} {H : Type*} [Fintype H]
    {T : Fin m → (Fin n → Graph112.Vertex) → Matrix H H ℂ} {ρ : Matrix H H ℂ}
    (code : MatrixCode (WordConf Graph112.conf n) m T ρ) :
    (m : ℝ) ≤ (55 / 2 : ℝ) ^ n := by
  have h := matrix_all_length_bound Graph112.features (by norm_num) code
  norm_num at h ⊢
  exact h

theorem quadric_capacity_bound : assistedCapacity Graph112.conf ≤ 55 / 2 := by
  have h := capacity_bound Graph112.features (by norm_num)
  norm_num at h ⊢
  exact h

/-- The finite-dimensional assisted capacity of the quadric is below its Lovász number. -/
theorem quadric_capacity_lt_theta : assistedCapacity Graph112.conf < QuadricTheta.lovaszTheta := by
  rw [QuadricTheta.lovaszTheta_eq]
  exact lt_of_le_of_lt quadric_capacity_bound (by norm_num)

#print axioms quadric_message_bound
#print axioms quadric_capacity_lt_theta

end ReleaseOne
