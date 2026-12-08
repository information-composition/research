import Release007.FFHTTypes
import Release007.FFHTForward
import Release007.FFHTCompactUniform

/-! An elementary type-concentration and selection argument. The universal
upper type bound and the polynomial number of realized types replace all
multinomial/Stirling estimates. A selected high-mass type near a fixed
faithful witness has a simultaneous lower bound under every positive row. -/
noncomputable section
open Set Finset Filter
open scoped BigOperators Topology
namespace Release007.StrictRaw.FFHT

variable {X : Type} [Fintype X] [DecidableEq X]

def typePolynomial (X : Type) [Fintype X] (n : ℕ) : ℝ :=
  ((n:ℝ)+1)^Fintype.card X

theorem typePolynomial_pos (X : Type) [Fintype X] (n : ℕ) : 0<typePolynomial X n := by
  unfold typePolynomial
  positivity

theorem typePolynomial_ge_one (X : Type) [Fintype X] (n : ℕ) : 1≤typePolynomial X n := by
  unfold typePolynomial
  exact one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) n])

theorem card_le_poly (n : ℕ) : (Fintype.card (TypeClass X n):ℝ)≤typePolynomial X n := by
  unfold typePolynomial
  exact_mod_cast typeClass_card_le (X:=X) n

theorem entropy_gap_away (r : X→ℝ) (hr : r∈faithfulSimplex X) (eps : ℝ) (heps:0<eps) :
    ∃ c>0,∀u∈stdSimplex ℝ X,eps≤dist u r→c≤relEntropy u r := by
  let K : Set (X→ℝ) := stdSimplex ℝ X ∩ {u | eps≤dist u r}
  have hK : IsCompact K := by
    apply (isCompact_stdSimplex X).inter_right
    exact isClosed_le continuous_const (continuous_id.dist continuous_const)
  have hpos : ∀u∈K,0<relEntropy u r := by
    intro u hu
    have hn : u≠r := by
      intro h
      have H : eps≤dist u r := hu.2
      rw [h,dist_self] at H
      linarith
    exact relEntropy_pos hu.1 hr.1 hr.2 hn
  obtain ⟨c,hc,h⟩:=hK.exists_forall_le' (relEntropy_continuous r).continuousOn hpos
  exact ⟨c,hc,fun u hu hd=>h u ⟨hu,hd⟩⟩

def typicalTypes (r : X→ℝ) (eps : ℝ) (n : ℕ) : Finset (TypeClass X n) :=
  univ.filter fun t=>dist (empirical t) r < eps

theorem atypical_mass_le (r : X→ℝ) (hr : r∈faithfulSimplex X)
    (eps c : ℝ) (gap:∀u∈stdSimplex ℝ X,eps≤dist u r→c≤relEntropy u r)
    {n:ℕ} (hn:0<n) :
    (∑ t:TypeClass X n,if dist (empirical t) r<eps then 0 else rowClassMass r t) ≤
      typePolynomial X n * Real.exp (-(n:ℝ)*c) := by
  calc
    _ ≤ ∑ _t:TypeClass X n, Real.exp (-(n:ℝ)*c) := by
      apply Finset.sum_le_sum
      intro t _
      by_cases h:dist (empirical t) r < eps
      · simp only [if_pos h]
        exact (Real.exp_pos _).le
      · simp only [if_neg h]
        have H:=gap (empirical t) (empirical_simplex hn t) (le_of_not_gt h)
        apply (type_upper r hr.2 hn t).trans
        apply Real.exp_le_exp.mpr
        nlinarith [mul_le_mul_of_nonneg_left H (show 0≤(n:ℝ) by positivity)]
    _ = (Fintype.card (TypeClass X n):ℝ)*Real.exp (-(n:ℝ)*c) := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (card_le_poly n) (Real.exp_pos _).le

theorem typical_mass_split (r : X→ℝ) (hr : r∈stdSimplex ℝ X) (eps:ℝ) (n:ℕ) :
    (∑ t∈typicalTypes r eps n,rowClassMass r t)+
      (∑ t:TypeClass X n,if dist (empirical t) r<eps then 0 else rowClassMass r t)=1 := by
  have he (t:TypeClass X n) :
      (if dist (empirical t) r<eps then rowClassMass r t else 0)+
        (if dist (empirical t) r<eps then 0 else rowClassMass r t)=rowClassMass r t := by
    by_cases h:dist (empirical t) r<eps <;> simp [h]
  rw [typicalTypes,Finset.sum_filter,←Finset.sum_add_distrib]
  simp_rw [he]
  exact rowClassMass_normalized hr n

theorem typical_mass_gt_half_of_small (r:X→ℝ) (hr:r∈faithfulSimplex X) (eps c:ℝ)
    (gap:∀u∈stdSimplex ℝ X,eps≤dist u r→c≤relEntropy u r) {n:ℕ} (hn:0<n)
    (small:typePolynomial X n*Real.exp (-(n:ℝ)*c)<1/2) :
    (1/2:ℝ)<∑ t∈typicalTypes r eps n,rowClassMass r t := by
  have h := atypical_mass_le r hr eps c gap hn
  have he := typical_mass_split r hr.1 eps n
  linarith

theorem exists_high_mass_type (r : X→ℝ) (eps:ℝ) (n:ℕ)
    (h:(1/2:ℝ)<∑ t∈typicalTypes r eps n,rowClassMass r t) :
    ∃ t:TypeClass X n,dist (empirical t) r<eps ∧
      1/(2*typePolynomial X n)<rowClassMass r t := by
  classical
  by_contra H
  have hle : ∀t∈typicalTypes r eps n,rowClassMass r t≤1/(2*typePolynomial X n) := by
    intro t ht
    by_contra hn
    exact H ⟨t,by simpa [typicalTypes] using ht,lt_of_not_ge hn⟩
  have hsum := Finset.sum_le_sum hle
  have hcard : ((typicalTypes r eps n).card:ℝ)≤typePolynomial X n := by
    apply le_trans _ (card_le_poly n)
    exact_mod_cast Finset.card_le_univ (typicalTypes r eps n)
  have hp := typePolynomial_pos X n
  have hbound : ((typicalTypes r eps n).card:ℝ)*(1/(2*typePolynomial X n))≤1/2 := by
    calc
      _ ≤ typePolynomial X n*(1/(2*typePolynomial X n)) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 1/2 := by field_simp [hp.ne']
  simp only [Finset.sum_const,nsmul_eq_mul] at hsum
  linarith

/-- A type that has substantial mass under any faithful normalized
auxiliary law has the standard polynomial-times-exponential lower bound
under every positive row, with the divergence evaluated at the actual type. -/
theorem type_lower_of_auxmass (r s : X→ℝ) (hr:r∈faithfulSimplex X) (hs:∀x,0<s x)
    {n:ℕ} (hn:0<n) (t:TypeClass X n) :
    rowClassMass r t*Real.exp (-(n:ℝ)*relEntropy (empirical t) s) ≤ rowClassMass s t := by
  have h:=type_log_ratio s r hn t (fun x _=>hs x) (fun x _=>hr.2 x)
  have hk:=relEntropy_nonneg (empirical_simplex hn t) hr.1 hr.2
  have hl : Real.log (rowClassMass r t)-(n:ℝ)*relEntropy (empirical t) s ≤
      Real.log (rowClassMass s t) := by
    nlinarith [mul_nonneg (show 0≤(n:ℝ) by positivity) hk]
  have H:=Real.exp_le_exp.mpr hl
  rw [sub_eq_add_neg,Real.exp_add,
    Real.exp_log (rowClassMass_support_pos r t (fun x _=>hr.2 x)),
    Real.exp_log (rowClassMass_support_pos s t (fun x _=>hs x))] at H
  simpa [neg_mul] using H

theorem type_lower_of_high_mass (r s:X→ℝ) (hr:r∈faithfulSimplex X) (hs:∀x,0<s x)
    {n:ℕ} (hn:0<n) (t:TypeClass X n) (mass:1/(2*typePolynomial X n)≤rowClassMass r t) :
    (1/(2*typePolynomial X n))*Real.exp (-(n:ℝ)*relEntropy (empirical t) s)≤rowClassMass s t :=
  (mul_le_mul_of_nonneg_right mass (Real.exp_pos _).le).trans (type_lower_of_auxmass r s hr hs hn t)


/-- Every fixed faithful distribution's empirical typical mass tends
above one half. The proof uses only the universal upper type estimate. -/
theorem eventually_typical (r:X→ℝ) (hr:r∈faithfulSimplex X) (eps:ℝ) (heps:0<eps) :
    ∀ᶠ n:ℕ in atTop,(1/2:ℝ)<∑ t∈typicalTypes r eps n,rowClassMass r t := by
  obtain ⟨c,hc,gap⟩:=entropy_gap_away r hr eps heps
  have hsmall:=eventually_poly_exp_lt (Fintype.card X) hc (by norm_num : 0<(1/2:ℝ))
  filter_upwards [eventually_gt_atTop (0:ℕ),hsmall] with n hn hs
  apply typical_mass_gt_half_of_small r hr eps c gap hn
  simpa [typePolynomial,neg_mul,mul_comm] using hs

/-- A single realized type near the fixed witness, with substantial mass
under that witness; no choice of an explicit rounded count vector. -/
theorem eventually_high_mass_type (r:X→ℝ) (hr:r∈faithfulSimplex X) (eps:ℝ) (heps:0<eps) :
    ∀ᶠ n:ℕ in atTop,∃ t:TypeClass X n,dist (empirical t) r<eps ∧
      1/(2*typePolynomial X n)<rowClassMass r t := by
  filter_upwards [eventually_typical r hr eps heps] with n hn
  exact exists_high_mass_type r eps n hn

end Release007.StrictRaw.FFHT
#print axioms Release007.StrictRaw.FFHT.entropy_gap_away
#print axioms Release007.StrictRaw.FFHT.exists_high_mass_type
#print axioms Release007.StrictRaw.FFHT.type_lower_of_auxmass

#print axioms Release007.StrictRaw.FFHT.eventually_typical
#print axioms Release007.StrictRaw.FFHT.eventually_high_mass_type
