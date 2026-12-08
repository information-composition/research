import Release007.AnalyticQuantumHinge
import Mathlib.Analysis.Convex.Continuous
/-! # The two true outer tails and convexity of the genuine matrix pencil
There is no choice of simultaneous diagonalization: A and B are arbitrary
positive definite complex matrices, in unrelated bases. Existence of cutoffs
comes from separate spectral lower bounds and the Loewner order. -/
noncomputable section
open Matrix Set Unitary
open scoped Matrix ComplexOrder MatrixOrder BigOperators Pointwise
namespace Release007.Analytic.QuantumHinge
variable {I : Type*} [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
theorem pencil_hermitian {A B : Mat I} (hA : A.IsHermitian) (hB : B.IsHermitian) (t : ℝ) :
    (A-t • B).IsHermitian :=
  hA.sub (IsSelfAdjoint.smul (IsSelfAdjoint.all t) hB)

def hingeProfile {A B : Mat I} (hA : A.IsHermitian) (hB : B.IsHermitian) (t : ℝ) :=
  positiveTrace (pencil_hermitian hA hB t)

theorem effect_pencil (E A B : Mat I) (t : ℝ) :
    (E*(A-t • B)).trace.re=(E*A).trace.re-t*(E*B).trace.re := by
  simp [Matrix.mul_sub,Matrix.trace_sub,Matrix.trace_smul]

theorem hinge_convex {A B : Mat I} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ConvexOn ℝ univ (hingeProfile hA hB) := by
  refine ⟨convex_univ,?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  let E := positiveProjector (pencil_hermitian hA hB (a*x+b*y))
  have hmax := projector_attains (pencil_hermitian hA hB (a*x+b*y))
  have hE : Effect E := hmax.1
  have he : (E*A).trace.re-(a*x+b*y)*(E*B).trace.re=hingeProfile hA hB (a*x+b*y) := by
    rw [←effect_pencil];exact hmax.2.2
  have bound (z : ℝ) : (E*A).trace.re-z*(E*B).trace.re≤hingeProfile hA hB z := by
    rw [←effect_pencil];exact true_positive_trace (pencil_hermitian hA hB z) E hE
  rw [←he]
  calc
    _ = a*((E*A).trace.re-x*(E*B).trace.re)+b*((E*A).trace.re-y*(E*B).trace.re) := by
      linear_combination -(E*A).trace.re*hab
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (bound x) ha) (mul_le_mul_of_nonneg_left (bound y) hb)

theorem hinge_continuous {A B : Mat I} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    Continuous (hingeProfile hA hB) := continuousOn_univ.mp ((hinge_convex hA hB).continuousOn isOpen_univ)

theorem positiveTrace_of_nonneg {A : Mat I} (hA : A.IsHermitian) (hp : A.PosSemidef) :
    positiveTrace hA=A.trace.re := by
  rw [hA.trace_eq_sum_eigenvalues]
  simp [positiveTrace,max_eq_left (hp.eigenvalues_nonneg _),Complex.re_sum]

theorem positiveTrace_of_nonpos {A : Mat I} (hA : A.IsHermitian) (hn : (-A).PosSemidef) :
    positiveTrace hA=0 := by
  have hh (i : I) : hA.eigenvalues i≤0 := by
    have he := hA.eigenvalues_mem_spectrum_real i
    have hm : -(hA.eigenvalues i)∈spectrum ℝ (-A) := by rw [←spectrum.neg_eq];simpa using he
    rw [hn.1.spectrum_real_eq_range_eigenvalues] at hm
    obtain ⟨j,hj⟩ := hm
    linarith [hn.eigenvalues_nonneg j]
  simp [positiveTrace,fun i => max_eq_right (hh i)]

/-- Unitary diagonalization gives lower and upper scalar Loewner bounds
without equating the bases in which two different matrices diagonalize. -/
private theorem scalar_spectral_bounds {A : Mat I} (hA : A.IsHermitian) (d D : ℝ)
    (hd : ∀i,d≤hA.eigenvalues i) (hD : ∀i,hA.eigenvalues i≤D) :
    d • (1:Mat I) ≤ A ∧ A≤D • (1:Mat I) := by
  classical
  let U := hA.eigenvectorUnitary
  let R := hA.eigenvalues
  let φ := conjStarAlgAut ℂ (Mat I) U
  have rot (s : ℝ) : φ (s • (1:Mat I))=s • (1:Mat I) := by
    change (conjStarAlgAut ℂ (Mat I) U) (s • (1:Mat I))=s • (1:Mat I)
    rw [conjStarAlgAut_apply,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one]
    simp
  have HL : (diagonalPencil R - d • (1:Mat I)).PosSemidef := by
    have h : diagonalPencil R - d • (1:Mat I)=diagonal (fun i => ((R i-d:ℝ):ℂ)) := by
      ext i j
      by_cases e : i=j
      · subst j;simp [diagonalPencil]
      · simp [diagonalPencil,e]
    rw [h]; apply PosSemidef.diagonal
    intro i
    change (0:ℂ)≤((hA.eigenvalues i-d:ℝ):ℂ)
    exact_mod_cast (sub_nonneg.2 (hd i))
  have HU : (D • (1:Mat I) - diagonalPencil R).PosSemidef := by
    have h : D • (1:Mat I) - diagonalPencil R=diagonal (fun i => ((D-R i:ℝ):ℂ)) := by
      ext i j
      by_cases e : i=j
      · subst j;simp [diagonalPencil]
      · simp [diagonalPencil,e]
    rw [h]; apply PosSemidef.diagonal
    intro i
    change (0:ℂ)≤((D-hA.eigenvalues i:ℝ):ℂ)
    exact_mod_cast (sub_nonneg.2 (hD i))
  have push (Y : Mat I) (h : Y.PosSemidef) : (φ Y).PosSemidef :=
    Unitary.isUnit_coe.posSemidef_star_right_conjugate_iff.2 h
  have spec : φ (diagonalPencil R)=A := hA.spectral_theorem.symm
  have l := push _ HL
  have u := push _ HU
  rw [map_sub,spec,rot] at l
  rw [map_sub,spec,rot] at u
  exact ⟨l,u⟩

theorem positive_pencil_near {A B : Mat I} [Nonempty I] (hA : A.PosDef) (hB : B.IsHermitian) :
    ∃ε : ℝ,0<ε ∧ ∀t∈Icc 0 ε, (A-t • B).PosSemidef := by
  classical
  let R (h : I→ℝ) := Finset.univ.image h
  have ne (h : I→ℝ) : (R h).Nonempty := Finset.univ_nonempty.image h
  let lo (h : I→ℝ) := (R h).min' (ne h)
  let hi (h : I→ℝ) := (R h).max' (ne h)
  have bounds (h : I→ℝ) (i : I) : lo h≤h i ∧ h i≤hi h :=
    ⟨(R h).min'_le _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)),
     (R h).le_max' _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩
  let d := lo hA.1.eigenvalues
  let H := max 1 (hi hB.eigenvalues)
  have hd : 0<d := by
    obtain ⟨i,_,h⟩ := Finset.mem_image.1 ((R hA.1.eigenvalues).min'_mem (ne _))
    change 0<(R hA.1.eigenvalues).min' (ne _)
    rw [←h];exact hA.eigenvalues_pos i
  have hH : 0<H := one_pos.trans_le (le_max_left ..)
  have hdom := (scalar_spectral_bounds hA.1 d (hi _) (fun i => (bounds _ i).1) (fun i => (bounds _ i).2)).1
  have hbd := (scalar_spectral_bounds hB (lo _) H (fun i => (bounds _ i).1)
      (fun i => (bounds _ i).2.trans (le_max_right ..))).2
  refine ⟨d/H,div_pos hd hH,?_⟩
  intro t ht
  have htd : t*H≤d := (le_div_iff₀ hH).1 ht.2
  have hsm : t • B≤ (t*H) • (1:Mat I) := by
    apply Matrix.le_iff.2
    rw [←smul_smul,←smul_sub]
    exact (Matrix.le_iff.1 hbd).smul ht.1
  have halg : (t*H) • (1:Mat I) ≤ d • (1:Mat I) := by
    apply Matrix.le_iff.2
    rw [←sub_smul]
    exact Matrix.PosSemidef.one.smul (sub_nonneg.2 htd)
  exact Matrix.le_iff.1 ((hsm.trans halg).trans hdom)

/-- Exact raw trace-affine and zero tails of the actual pencil hinge, positive
definiteness of the two matrices suffices. This includes noncommuting pairs. -/
theorem genuine_outer_tails {A B : Mat I} [Nonempty I] (hA : A.PosDef) (hB : B.PosDef) :
    ∃ L>0,∃ U>0, (∀t∈Icc 0 L,hingeProfile hA.1 hB.1 t=A.trace.re-t*B.trace.re) ∧
      ∀t≥U,hingeProfile hA.1 hB.1 t=0 := by
  obtain ⟨L,hL,hleft⟩ := positive_pencil_near hA hB.1
  obtain ⟨e,he,hright⟩ := positive_pencil_near hB hA.1
  refine ⟨L,hL,e⁻¹,inv_pos.2 he,?_,?_⟩
  · intro t ht
    rw [hingeProfile,positiveTrace_of_nonneg _ (hleft t ht)]
    simp [Matrix.trace_sub,Matrix.trace_smul]
  · intro t ht
    have hp : 0<t := (inv_pos.2 he).trans_le ht
    have hi : t⁻¹≤e := by
      rw [inv_le_comm₀ hp he]
      exact ht
    have hh := (hright t⁻¹ ⟨(inv_pos.2 hp).le,hi⟩).smul hp.le
    have hh' : (-(A-t • B)).PosSemidef := by
      simpa only [smul_sub,smul_smul,mul_inv_cancel₀ hp.ne',one_smul,neg_sub] using hh
    exact positiveTrace_of_nonpos _ hh'

#print axioms hinge_convex
#print axioms genuine_outer_tails
end Release007.Analytic.QuantumHinge
