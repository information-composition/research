import CatalystSize.TernaryPencil

/-! # Positivity for the witness of Addendum Theorem 1 -/

open scoped ComplexOrder Matrix

noncomputable section
namespace Release010.Ternary

private theorem quadratic_real {ι : Type*} [Fintype ι] {M : Matrix ι ι ℂ}
    (hM : M.IsHermitian) (z : ι → ℂ) : (star z ⬝ᵥ (M *ᵥ z)).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  change star _ = _
  rw [← Matrix.star_dotProduct, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, hM.eq]

private theorem off_diagonal_bound (z a v : ℂ) (b : ℝ) (hb : ‖a‖ ≤ b) :
    -(b * (‖z‖ ^ 2 + ‖v‖ ^ 2) / 2) ≤ (star z * (a * v)).re := by
  apply (neg_le_neg ?_).trans (neg_le_of_abs_le (Complex.abs_re_le_norm _))
  simp only [norm_mul, Complex.star_def, Complex.norm_conj]
  calc
    ‖z‖ * (‖a‖ * ‖v‖) ≤ b * (‖z‖ * ‖v‖) := by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_right hb (by positivity)
    _ ≤ b * (‖z‖ ^ 2 + ‖v‖ ^ 2) / 2 := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖z‖ - ‖v‖)])
        ((norm_nonneg _).trans hb)

/-- Hermitian diagonal dominance with specified symmetric off-diagonal bounds. -/
private theorem psd_of_diagonal_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (hM : M.IsHermitian) (w : ι → ι → ℝ)
    (hs : ∀ i j, w i j = w j i) (hw : ∀ i, w i i = 0)
    (hdiag : ∀ i, ∑ j, w i j ≤ (M i i).re) (hoff : ∀ i j, i ≠ j → ‖M i j‖ ≤ w i j) :
    M.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hM fun z => ?_
  refine Complex.nonneg_iff.mpr ⟨?_, (quadratic_real hM z).symm⟩
  let f (i : ι) := ‖z i‖ ^ 2
  have h (i j : ι) : (if i = j then (M i i).re * f i else 0) -
      w i j * (f i + f j) / 2 ≤ (star (z i) * (M i j * z j)).re := by
    by_cases hij : i = j
    · subst j
      simp only [if_true, hw, zero_mul, zero_div, sub_zero, f]
      rw [← mul_left_comm, mul_comm (star (z i)), Complex.star_def, Complex.mul_conj']
      rw [← Complex.ofReal_pow]
      exact le_of_eq (by rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero])
    · simp only [if_neg hij, zero_sub, f]
      exact off_diagonal_bound _ _ _ _ (hoff i j hij)
  have hrow (i : ι) : (∑ j, (if i = j then (M i i).re * f i else 0)) = (M i i).re * f i := by
    simp
  have hcost : ∑ i, ∑ j, w i j * (f i + f j) / 2 = ∑ i, (∑ j, w i j) * f i := by
    simp only [mul_add, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib]
    have hsym : ∑ i, ∑ j, w i j * f j = ∑ i, ∑ j, w i j * f i := by
      rw [Finset.sum_comm]
      simp_rw [hs]
    rw [hsym]
    simp only [← Finset.sum_mul]
    ring
  have hb := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => h i j))
  simp only [Finset.sum_sub_distrib, hrow, hcost] at hb
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, Complex.re_sum]
  exact (sub_nonneg.mpr (Finset.sum_le_sum (fun i _ =>
    mul_le_mul_of_nonneg_right (hdiag i) (by dsimp [f]; positivity)))).trans hb

private def rect (r c : ℝ) : ℂ := (r : ℂ) + (c : ℂ) * Complex.I

@[simp] private theorem re_rect (r c : ℝ) : (rect r c).re = r := by
  simp [rect, Complex.add_re, Complex.mul_re]

@[simp] private theorem im_rect (r c : ℝ) : (rect r c).im = c := by
  simp [rect, Complex.add_im, Complex.mul_im]

private theorem conj_rect (r c : ℝ) : star (rect r c) = rect r (-c) := by
  apply Complex.ext <;> simp

private theorem star_two : (starRingEnd ℂ) (2 : ℂ) = 2 := by
  change star (2 : ℂ) = 2
  apply Complex.ext <;> norm_num

private def choiCoordinates (δ u v w : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  let a := δ / 8 + v / 2
  let b := 3 * δ * w / 2
  let c := 3 * δ * w + 2 * u
  !![rect (2 - 3 * δ ^ 2 / 2 + 4 * δ * v) 0, rect a b, rect a (-b), rect 0 c;
     rect a (-b), rect (1 / 4) 0, rect 0 (-w / 2), rect (1 / 8) w;
     rect a b, rect 0 (w / 2), rect (1 / 4) 0, rect (-1 / 8) w;
     rect 0 (-c), rect (1 / 8) (-w), rect (-1 / 8) (-w), rect (1 / 2) 0]

private def choiScale (δ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1 / 2, 0, 0, (δ : ℂ) / 2;
     0, δ, 0, 0;
     0, 0, δ, 0;
     1 / 2, 0, 0, -(δ : ℂ) / 2]

private def wBound : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 1 / 32, 1 / 32, 1 / 32;
     1 / 32, 0, 1 / 32, 1 / 6;
     1 / 32, 1 / 32, 0, 1 / 6;
     1 / 32, 1 / 6, 1 / 6, 0]

private theorem coordinates_psd {δ u v w : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 1 / 216)
    (hu : |u| ≤ 1 / 100) (hv : |v| ≤ 1 / 1024) (hw : |w| ≤ 1 / 1024) :
    (choiCoordinates δ u v w).PosSemidef := by
  have hadd (r c : ℝ) : ‖rect r c‖ ≤ |r| + |c| := by
    simpa using Complex.norm_le_abs_re_add_abs_im (rect r c)
  have ha : |δ / 8 + v / 2| + |3 * δ * w / 2| ≤ 1 / 32 := by
    have hh := abs_add_le (δ / 8) (v / 2)
    rw [abs_div, abs_div, abs_of_nonneg hd] at hh
    norm_num at hh
    rw [abs_div, abs_mul, abs_mul, abs_of_nonneg hd]
    norm_num
    nlinarith [mul_le_mul_of_nonneg_left hw hd, hv]
  have hc : |3 * δ * w + 2 * u| ≤ 1 / 32 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hd]
    norm_num
    nlinarith [mul_le_mul_of_nonneg_left hw hd, hu]
  have ha' : |δ / 8 + v / 2| + 3 * |δ| * |w| / 2 ≤ 1 / 32 := by
    simpa [abs_div, abs_mul] using ha
  have hc' : |-(2 * u) + -(3 * δ * w)| ≤ 1 / 32 := by
    rw [← neg_add, abs_neg, add_comm]
    exact hc
  refine psd_of_diagonal_bounds _ ?_ wBound ?_ ?_ ?_ ?_
  · apply Matrix.IsHermitian.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [choiCoordinates, conj_rect, neg_div]
  · intro i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro i
    fin_cases i <;> rfl
  · intro i
    fin_cases i <;>
      norm_num [wBound, choiCoordinates, Fin.sum_univ_succ]
    nlinarith [mul_le_mul_of_nonneg_left (abs_le.mp hv).1 hd, mul_le_mul_of_nonneg_left hd' hd]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> try contradiction
    all_goals
      simp [choiCoordinates, wBound]
      refine (hadd _ _).trans ?_
      first
      | simpa only [abs_neg, abs_zero, zero_add] using hc
      | simpa [abs_div, abs_mul, abs_neg] using ha'
      | norm_num [abs_div, abs_neg] <;> first | exact hc' | linarith

private def weightedBranch (δ u v w : ℝ) : QubitMap :=
  let d : ℂ := δ
  ((1 - d ^ 2) / 2) • LinearMap.id + (d ^ 2 / 2) • reset +
    (d * (u : ℂ)) • rotation + (d * (v : ℂ)) • linearOutcome +
    (d ^ 2 * (w : ℂ)) • constantOutcome

set_option maxHeartbeats 2000000 in
private theorem weighted_choi (δ u v w : ℝ) :
    (choi (weightedBranch δ u v w)).submatrix
      (finProdFinEquiv (m := 2) (n := 2)).symm (finProdFinEquiv (m := 2) (n := 2)).symm =
      choiScale δ * choiCoordinates δ u v w * (choiScale δ)ᴴ := by
  have he : (⇑(finProdFinEquiv (m := 2) (n := 2)).symm) =
      (![ (0, 0), (0, 1), (1, 0), (1, 1)] : Fin 4 → Fin 2 × Fin 2) := by
    funext i
    fin_cases i <;> rfl
  have htrace (i j : Fin 2) : (Matrix.single i j (1 : ℂ)).trace = if i = j then 1 else 0 := by
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.trace, Fin.sum_univ_succ, Matrix.single_apply]
  rw [he]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [choi, Matrix.submatrix, weightedBranch, choiScale, choiCoordinates,
      rect, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ, reset, rotation,
      linearOutcome, constantOutcome, matrixMap_apply, entry, sigma, htrace,
      Matrix.single_apply, Complex.star_def, star_two] <;> ring

/-- Each of the six physical branch maps is completely positive in the paper's convention. -/
theorem branch_choi_psd {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 1 / 216) (x : Fin 3) (y : Fin 2) :
    (choi (branch δ y x)).PosSemidef := by
  let w : ℝ := sign y / 1024
  let u := s x / 2 + w * e x
  let v := w * s x
  have hbranch : branch δ y x = weightedBranch δ u v w := by
    simp only [branch, total, weightedBranch, u, v, w]
    push_cast
    module
  have hu : |u| ≤ 1 / 100 := by fin_cases x <;> fin_cases y <;> norm_num [u, w, s, e, sign]
  have hv : |v| ≤ 1 / 1024 := by fin_cases x <;> fin_cases y <;> norm_num [v, w, s, sign]
  have hw : |w| ≤ 1 / 1024 := by fin_cases y <;> norm_num [w, sign]
  rw [hbranch, ← Matrix.posSemidef_submatrix_equiv (finProdFinEquiv (m := 2) (n := 2)).symm,
    weighted_choi]
  exact (coordinates_psd hd hd' hu hv hw).mul_mul_conjTranspose_same _

/-- The stationary density has the addendum's uniform floor `H ≥ I/4`. -/
theorem stationary_floor (t : ℝ) :
    (stationary t - (1 / 4 : ℂ) • (1 : Qubit)).PosSemidef := by
  let z : ℂ := (1 - (t : ℂ) * Complex.I) / (4 * (1 + (t : ℂ) ^ 2))
  have hD : 0 < 1 + t ^ 2 := by positivity
  have hz : Complex.normSq z = 1 / (16 * (1 + t ^ 2)) := by
    dsimp [z]
    rw [Complex.normSq_div, Complex.normSq_mul]
    have hnum : Complex.normSq (1 - (t : ℂ) * Complex.I) = 1 + t ^ 2 := by
      simp [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.mul_im] <;> ring
    have hden : Complex.normSq (1 + (t : ℂ) ^ 2) = (1 + t ^ 2) ^ 2 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.normSq_ofReal]
      ring
    rw [hnum, hden]
    have h4 : Complex.normSq (4 : ℂ) = 16 := by norm_num [Complex.normSq_apply]
    rw [h4]
    field_simp [hD.ne']
  have hzle : Complex.normSq z ≤ 1 / 16 := by
    rw [hz, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 16)]
    nlinarith [sq_nonneg t]
  let a : Fin 2 → ℂ := ![1 / 2, 2 * star z]
  let d : Fin 2 → ℂ := ![0, ((1 / 4 - 4 * Complex.normSq z : ℝ) : ℂ)]
  have hdiag : (Matrix.diagonal d).PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro i
    have hpos : 0 ≤ 1 / 4 - 4 * Complex.normSq z := by linarith
    fin_cases i
    · exact le_rfl
    · exact Complex.nonneg_iff.mpr ⟨hpos, rfl⟩
  have hzstar : star z = (1 + (t : ℂ) * Complex.I) / (4 * (1 + (t : ℂ) ^ 2)) := by
    simp [z, sub_neg_eq_add]
  have hstate : stationary t = !![1 / 2, z; star z, 1 / 2] := by
    rw [hzstar]
    rfl
  have hmul : star z * z = (Complex.normSq z : ℂ) := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj]
  have hmul' : (starRingEnd ℂ) z * z = (Complex.normSq z : ℂ) := hmul
  have hdecomp : stationary t - (1 / 4 : ℂ) • (1 : Qubit) =
      Matrix.vecMulVec a (star a) + Matrix.diagonal d := by
    rw [hstate]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.vecMulVec, a, d, star_two] <;>
      push_cast <;> ring_nf
    linear_combination 4 * hmul'.symm
  exact hdecomp ▸ (Matrix.posSemidef_vecMulVec_self_star a).add hdiag

theorem stationary_posDef (t : ℝ) : (stationary t).PosDef := by
  have hI : ((1 / 4 : ℂ) • (1 : Qubit)).PosDef :=
    Matrix.PosDef.one.smul (by norm_num [Complex.lt_def])
  convert Matrix.PosDef.posSemidef_add (stationary_floor t) hI using 1
  abel

/-- The explicit family gives a faithful qubit witness at every allowed tuning and every node set. -/
def quantumWitness {I : Type*} (t : I → ℝ) {δ : ℝ}
    (hd : 0 ≤ δ) (hd' : δ ≤ 1 / 216) :
    FaithfulQubitWitness (fun i => input δ (t i)) (fun i => output δ (t i)) where
  state i := stationary (t i)
  outcome := branch δ
  state_pos i := stationary_posDef (t i)
  state_trace i := stationary_trace (t i)
  completely_positive y x := branch_choi_psd hd hd' x y
  trace_preserving := branch_trace_preserving δ
  product_return i y := branch_product δ (t i) y

#print axioms branch_choi_psd
#print axioms stationary_floor
#print axioms quantumWitness

end Release010.Ternary
