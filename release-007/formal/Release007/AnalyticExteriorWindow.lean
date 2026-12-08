import Release007.AnalyticTropicalMeasurement
/-! # The true finite table's exterior exponential window
Combine the simultaneous finite measurement with the genuine Dirichlet
profile bound, to obtain the exterior half of Eq. (13) with an explicit
dimension-dependent logarithmic coefficient. -/
noncomputable section
open Set Matrix
open scoped BigOperators ComplexOrder
namespace Release007.Analytic.QuantumHinge
variable {I O J : Type*} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype O] [Fintype J]

def RayPOVM.tableExterior (D : RayPOVM I O) (A : Mat I) (B : J→Mat I) (u : J→ℝ) (t : ℝ) :=
    ∑o,D.row A o*Real.exp (t*D.atomRate A B u o)

theorem RayPOVM.tableExterior_eq (D : RayPOVM I O) {A : Mat I} (ha : A.PosDef) (B : J→Mat I)
    (hb : ∀j,(B j).PosDef) (u : J→ℝ) (t : ℝ) :
    D.tableExterior A B u t=∑o,(D.row A o)^(1+t)*∏j,(D.row (B j) o)^(-t*u j) := by
  apply Finset.sum_congr rfl;intro o _
  have pp:=D.row_pos ha o
  simp_rw [RayPOVM.atomRate,Real.rpow_def_of_pos pp,
    fun j=>Real.rpow_def_of_pos (D.row_pos (hb j) o)]
  rw [←Real.exp_sum,←Real.exp_add,show D.row A o=Real.exp (Real.log (D.row A o)) from (Real.exp_log pp).symm]
  rw [Real.log_exp,←Real.exp_add]
  congr 1
  rw [mul_sub,Finset.mul_sum]
  ring_nf
  rw [Finset.sum_neg_distrib]
  simp_rw [show ∀j,t*Real.log (D.row (B j) o)*u j=t*u j*Real.log (D.row (B j) o) by intro j;ring]
  ring

theorem RayPOVM.tableExterior_bounds [Nonempty O] (D : RayPOVM I O) {A : Mat I} (ha : A.PosDef) :
    ∃m : ℝ,0<m ∧ ∀(B:J→Mat I)(u:J→ℝ)(t H δ:ℝ),0≤t→
      (∀o,D.atomRate A B u o≤H)→(∃o,H-δ≤D.atomRate A B u o)→
      m*Real.exp (t*(H-δ))≤D.tableExterior A B u t ∧ D.tableExterior A B u t≤A.trace.re*Real.exp (t*H) := by
  classical
  let L := Finset.univ.image (D.row A)
  have hL : L.Nonempty := Finset.univ_nonempty.image _
  let m := L.min' hL
  have hm : 0<m := by
    obtain ⟨o,_,h⟩:=Finset.mem_image.1 (Finset.min'_mem L hL)
    change 0<L.min' hL
    rw [←h];exact D.row_pos ha o
  refine ⟨m,hm,?_⟩;intro B u t H δ ht hub ⟨o,ho⟩
  have hb : m≤D.row A o:=Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  refine ⟨(mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ho ht)) hm.le).trans ?_,?_⟩
  · exact (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le).trans
      (Finset.single_le_sum (fun i (_ : i∈Finset.univ)=>mul_nonneg (D.row_pos ha i).le (Real.exp_pos (t*D.atomRate A B u i)).le) (Finset.mem_univ o))
  · unfold RayPOVM.tableExterior
    rw [←D.row_mass A,Finset.sum_mul]
    exact Finset.sum_le_sum (fun o _=>mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hub o) ht)) (D.row_pos ha o).le)

theorem log_window {M Z A B C T t h δ : ℝ} {d : ℕ} (hM : 0<M) (hZ : 0<Z)
    (hA : 0<A) (hB : 0<B) (hC : 0<C) (hT : 0<T) (ht : 0≤t) (hδ : 0≤δ)
    (lo : A*Real.exp (t*h)≤M)
    (hi : M≤B*(1+t)^d*Real.exp (t*h))
    (zlo : C*Real.exp (t*(h-δ))≤Z)
    (zhi : Z≤T*Real.exp (t*h)) :
    |Real.log (M/Z)|≤|Real.log (A/T)|+|Real.log (B/C)|+δ*t+d*Real.log (1+t) := by
  have htp : 0<1+t:=by linarith
  have hlog : 0≤Real.log (1+t) := Real.log_nonneg (by linarith)
  have bound₁:=Real.log_le_log (mul_pos hA (Real.exp_pos _)) lo
  have bound₂:=Real.log_le_log hM hi
  have bound₃:=Real.log_le_log (mul_pos hC (Real.exp_pos _)) zlo
  have bound₄:=Real.log_le_log hZ zhi
  simp only [Real.log_mul hA.ne' (Real.exp_pos _).ne', Real.log_mul (mul_pos hB (pow_pos htp d)).ne'
      (Real.exp_pos _).ne',Real.log_mul hB.ne' (pow_pos htp d).ne',Real.log_mul hC.ne' (Real.exp_pos _).ne',
      Real.log_mul hT.ne' (Real.exp_pos _).ne',Real.log_pow,Real.log_exp] at bound₁ bound₂ bound₃ bound₄
  rw [Real.log_div hA.ne' hT.ne',Real.log_div hM.ne' hZ.ne',Real.log_div hB.ne' hC.ne',abs_le]
  constructor <;> nlinarith [le_abs_self (Real.log A-Real.log T),neg_abs_le (Real.log A-Real.log T),
     le_abs_self (Real.log B-Real.log C),abs_nonneg (Real.log A-Real.log T),abs_nonneg (Real.log B-Real.log C),
     mul_nonneg hδ ht,mul_nonneg (Nat.cast_nonneg d : (0:ℝ)≤d) hlog]


/-- Eq. (13), uncorrected exterior window for every t≥1, uniformly in active
direction, using actual positive finite row monomials and the genuine
noncommuting Dirichlet profile. Separate row scaling cancels from the quotient. -/
theorem uniform_exterior_window {A : Mat I} (hA : A.PosDef) (n : ℕ) (B : Fin (n+1)→Mat I)
    (hB : ∀j,(B j).PosDef) {δ : ℝ} (hδ : 0<δ) :
    ∃(G : Finset (UnitRay I))(D : RayPOVM I (G⊕I))(K : ℝ), ∀t≥1,
      ∀u : Fin (n+1)→ℝ,(∀i,0<u i)→ (∑i,u i=1)→
       |Real.log (exteriorProfile A n B t u/D.tableExterior A B u t)|≤
         K+δ*t+(2*Fintype.card I)*Real.log (1+t) := by
  classical
  let H : Option (Fin (n+1))→Mat I := fun i=>i.elim A B
  have hH : ∀i,(H i).PosDef := by intro i;cases i with | none=>exact hA | some j=>exact hB j
  obtain ⟨G,D,hD⟩:=uniform_measurement_tropical H hH hδ
  obtain ⟨c,C,hc,hC,hquant⟩:=exterior_rate_uniform hA n B hB
  obtain ⟨m,hm,hclass⟩:=D.tableExterior_bounds (J:=Fin (n+1)) hA
  have hT : 0<A.trace.re := by
    rw [←D.row_mass A]
    exact Finset.sum_pos (fun o _=>D.row_pos hA o) Finset.univ_nonempty
  refine ⟨G,D,|Real.log (c/A.trace.re)|+|Real.log (C/m)|,?_⟩
  intro t ht u hu hsum
  have ht' : 0≤t:=by linarith
  obtain ⟨hi,lo⟩:=hD none some u (fun i=>(hu i).le) hsum
  obtain ⟨zl,zu⟩:=hclass B u t (maxRayRate A B u) δ ht' hi lo
  obtain ⟨ml,mu⟩:=hquant t ht u hu hsum
  have hh:=log_window (lt_of_lt_of_le (mul_pos hc (Real.exp_pos _)) ml)
    (lt_of_lt_of_le (mul_pos hm (Real.exp_pos _)) zl) hc hC hm hT ht' hδ.le ml mu zl zu
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using hh

#print axioms uniform_exterior_window

#print axioms RayPOVM.tableExterior_eq
#print axioms RayPOVM.tableExterior_bounds
end Release007.Analytic.QuantumHinge