import CatalystSize.SharpFamily

/-! # Exact rational tables for the sharp lower bound -/

noncomputable section
namespace Release010.Sharp

def left {F : Type*} [Field F] : F := 288797210208528824 / 2^60
def right {F : Type*} [Field F] : F := 288797210208528825 / 2^60
def width {F : Type*} [Field F] : F := right - left

def α : ℚ := κ * d^2 * η * width^2 / 1200

theorem alpha_pos : 0 < α := by norm_num [α, κ, d, η, width, left, right]

abbrev Grid (m : ℕ) := Fin (8*m+1)

def tuning (m : ℕ) : ℚ := d/(m : ℚ)

def node (m : ℕ) (i : Grid m) : ℚ :=
  left + ((i.val : ℚ)+1)*width/(8*(m : ℚ)+2)

def gridInput (m : ℕ) (i : Grid m) (j : Fin 3) : ℚ := input (tuning m) (node m i) j
def gridOutput (m : ℕ) (i : Grid m) (y : Fin 2) : ℚ := output (tuning m) (node m i) y

abbrev gridP (m : ℕ) (i : Grid m) (j : Fin 3) : ℝ := gridInput m i j
abbrev gridQ (m : ℕ) (i : Grid m) (y : Fin 2) : ℝ := gridOutput m i y

theorem tuning_pos {m : ℕ} (hm : 1 ≤ m) : 0 < (tuning m : ℝ) := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  push_cast [tuning, d]
  positivity

theorem tuning_le {m : ℕ} (hm : 1 ≤ m) : (tuning m : ℝ) ≤ d := by
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  push_cast [tuning, d]
  exact div_le_self (by positivity) hm'

theorem grid_cast_input (m : ℕ) (i : Grid m) (j : Fin 3) :
    gridP m i j = input (tuning m : ℝ) (node m i : ℝ) j := by
  fin_cases j <;> simp [gridP, gridInput, input, u, v, D, μ]

theorem grid_cast_output (m : ℕ) (i : Grid m) (y : Fin 2) :
    gridQ m i y = output (tuning m : ℝ) (node m i : ℝ) y := by
  fin_cases y <;> simp [gridQ, gridOutput, output, h, D, κ, Ternary.sign]

theorem node_mem (m : ℕ) (i : Grid m) :
    (node m i : ℝ) ∈ Set.Icc (left : ℝ) right := by
  have hi : (i.val : ℝ) + 1 ≤ 8*(m : ℝ)+2 :=
    by exact_mod_cast (show i.val+1 ≤ 8*m+2 by have := i.isLt; omega)
  have hw : (0 : ℝ) ≤ width := by norm_num [width, left, right]
  have hD : 0 < 8*(m : ℝ)+2 := by positivity
  have hu : 0 ≤ ((i.val : ℝ)+1)*width/(8*(m : ℝ)+2) := by positivity
  have hv : ((i.val : ℝ)+1)*width/(8*(m : ℝ)+2) ≤ width :=
    (div_le_iff₀ hD).mpr (by nlinarith [mul_le_mul_of_nonneg_right hi hw])
  have hc : (node m i : ℝ) = left + ((i.val : ℝ)+1)*width/(8*(m : ℝ)+2) := by
    norm_num [node, width, left, right]
  rw [hc]
  refine ⟨by linarith, ?_⟩
  dsimp [width] at hv ⊢
  linarith

theorem interval_subset : Set.Icc (left : ℝ) right ⊆ J₀ :=
  Set.Icc_subset_Icc (by norm_num [left]) (by norm_num [right])

theorem node_in_arc (m : ℕ) (i : Grid m) : (node m i : ℝ) ∈ J₀ :=
  interval_subset (node_mem m i)

theorem node_strictMono (m : ℕ) : StrictMono (fun i : Grid m => (node m i : ℝ)) := by
  intro i j hij
  have hval : (i.val : ℝ) < j.val := by exact_mod_cast hij
  have hw : (0 : ℝ) < width := by norm_num [width, left, right]
  have hc (i : Grid m) :
      (node m i : ℝ) = left + ((i.val : ℝ)+1)*width/(8*(m : ℝ)+2) := by
    norm_num [node, width, left, right]
  change (node m i : ℝ) < (node m j : ℝ)
  rw [hc, hc]
  gcongr

theorem gridP_positive {m : ℕ} (hm : 1 ≤ m) : PositiveNormalized (gridP m) :=
  ⟨fun i j => by rw [grid_cast_input]; exact input_pos (tuning_pos hm) (tuning_le hm) (node_in_arc m i) j,
    fun i => by simp only [grid_cast_input, input_sum]⟩

theorem gridQ_positive {m : ℕ} (hm : 1 ≤ m) : PositiveNormalized (gridQ m) :=
  ⟨fun i y => by
    rw [grid_cast_output]
    exact (by norm_num : (0 : ℝ) < 1/4).trans_le
      (output_floor (tuning_pos hm).le (tuning_le hm) (node_in_arc m i) y),
    fun i => by simp only [grid_cast_output, output_sum]⟩

theorem grid_quantum {m : ℕ} (hm : 1 ≤ m) :
    PositiveNormalized (gridInput m) ∧ PositiveNormalized (gridOutput m) ∧
      Nonempty (FaithfulQubitWitness (gridP m) (gridQ m)) := by
  have hP := gridP_positive hm
  have hQ := gridQ_positive hm
  refine ⟨⟨fun i j => Rat.cast_pos.mp (hP.1 i j), fun i => ?_⟩,
    ⟨fun i j => Rat.cast_pos.mp (hQ.1 i j), fun i => ?_⟩, ?_⟩
  · apply Rat.cast_injective (α := ℝ)
    simpa only [Rat.cast_sum, Rat.cast_one] using hP.2 i
  · apply Rat.cast_injective (α := ℝ)
    simpa only [Rat.cast_sum, Rat.cast_one] using hQ.2 i
  · rw [show gridP m = _ from funext fun i => funext (grid_cast_input m i),
        show gridQ m = _ from funext fun i => funext (grid_cast_output m i)]
    exact ⟨quantumWitness (fun i => (node m i : ℝ)) (node_in_arc m)
      (tuning_pos hm).le (tuning_le hm)⟩

/-- The quantitative three-point obstruction after the global rare slope bound. -/
def InflectionSeparation : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∀ S : Finset (Grid m), 3 ≤ S.card →
    ∀ a b c : ℝ, |c| ≤ 2*(M : ℝ)^2*(tuning m : ℝ)^2 →
      ∃ i ∈ S, (α : ℝ)/(m : ℝ)^4 <
        |a+b*u (node m i : ℝ)+c*v (node m i : ℝ)-gridQ m i 0|

#print axioms grid_quantum

end Release010.Sharp
