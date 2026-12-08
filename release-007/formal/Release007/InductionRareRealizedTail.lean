import Release007.InductionRareFormalTail

/-! Uniform outer tail for **realized polynomial** approximants. No rate
depends on the new approximation degree. The coefficient range may grow
as exp(J(1+B)); B itself is chosen only after the rare weight ε. -/
noncomputable section
namespace Release007.Graded.RareAtlas
open StrictRaw Harmonic RareBounds
open scoped BigOperators
set_option maxHeartbeats 1000000
variable {I X Y G:Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype X] [Fintype Y] [AddCommGroup G] [DecidableEq G]
variable {P:Table I X} {Q:Table I Y} {a:X→G} {b:Y→G} {H:Flags I G} {V:Finset G}
variable (R:RareAtlas P Q a b H V)

/-- Realized bulk, relative to the common positive denominator monomial
sum. Separate tilt budgets account for the actual mass discarded for the
rare labels, and the tiny vertex correction after Bernstein approximation. -/
def realized (L ε:ℝ) (D:ExteriorData I) (t:ℝ) (b₀:Flag (H:=H)→I→ℝ) (ρ:Flag (H:=H)→ℝ) (c:Flag (H:=H)):ℝ:=
  baseline (traceTable H) D t c * (Real.exp (dot (ray D t) (R.tilt L ε c)) *
    Real.exp (dot (ray D t) (b₀ c)) * ρ c)

theorem bulk_scale (p:Table I X) (a:X→G) {C:Type} [Fintype C] (d:C→G) (z:G)
    (f h:C→ℝ) (α:I→ℝ) (s:ℝ) (h₁:∀c,f c≤h c*s):
    bulk p a d z f α≤bulk p a d z h α*s:=by
  unfold bulk;rw [Finset.sum_mul]
  apply Finset.sum_le_sum;intro u _
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (h₁ u.1.2) (Real.exp_pos (score α p u.1.1)).le

theorem realized_target_bound {F:Profile I (Flag (H:=H))} {K L ε B J:ℝ}
    (bounds:BulkBound P Q a b H.grade (traceTable H) F K)
    (tilt:∀i c,|R.tilt L ε c i|≤1) (jb:0≤J) (b1:1≤B)
    (b₀:Flag (H:=H)→I→ℝ) (bb:∀c i,|b₀ c i|≤1)
    (D:ExteriorData I) (z:Z (V:=V)) (t:ℝ) (ht:B≤t) (ρ:Flag (H:=H)→ℝ)
    (nn:∀c,0≤ρ c) (cap:∀c,ρ c≤Real.exp (J*(1+B))):
    bulk Q b H.grade z.1 (R.realized L ε D t b₀ ρ) (ray D t)≤K*Real.exp (t*(K+6+2*J)):=by
  have t1:=b1.trans ht
  have p0:0≤t:=zero_le_one.trans t1
  let s:=Real.exp (t*(6+2*J))
  have cf(c:Flag (H:=H)):R.realized L ε D t b₀ ρ c≤baseline (traceTable H) D t c*s:=by
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    have u:=ray_abs_dot D t p0 (R.tilt L ε c) (C:=1) (fun i=>tilt i c)
    have v:=ray_abs_dot D t p0 (b₀ c) (C:=1) (bb c)
    simp only [mul_one] at u v
    have φ:=mul_le_mul_of_nonneg_left (cap c)
      (mul_pos (Real.exp_pos (dot (ray D t) (R.tilt L ε c))) (Real.exp_pos (dot (ray D t) (b₀ c)))).le
    apply φ.trans
    dsimp only [s]
    rw [←Real.exp_add,←Real.exp_add];apply Real.exp_le_exp.mpr
    have jm:=mul_le_mul_of_nonneg_left (show 1+B≤2*t by linarith only [t1,ht]) jb
    linarith only [(le_abs_self _).trans u,(le_abs_self _).trans v,jm,t1,show t*(6+2*J)=6*t+J*(2*t) by ring]
  calc
    _ ≤ bulk Q b H.grade z.1 (baseline (traceTable H) D t) (ray D t)*s:=
          bulk_scale _ _ _ _ _ _ _ _ cf
    _ ≤ (K*Real.exp (t*K))*s:=mul_le_mul_of_nonneg_right (bounds.traceTarget _ _ t1 _) (Real.exp_pos _).le
    _ = _:=by dsimp [s];rw [show t*(K+6+2*J)=t*K+t*(6+2*J) by ring,Real.exp_add];ring

theorem realized_tail {F:Profile I (Flag (H:=H))} {K L ε M c J T:ℝ}
    (bounds:BulkBound P Q a b H.grade (traceTable H) F K)
    (sur:∀(D:ExteriorData I) (z:Z (V:=V)) t,t≥T→c*Real.exp (t*M)≤R.rareGap L z (ray D t))
    (hc:0<c) (hm:K+6+2*J<M) (jb:0≤J) (ep:0<ε)
    (tilt:∀i c,|R.tilt L ε c i|≤1):
    ∃B₀:ℝ,1≤B₀ ∧ ∀B≥B₀,∀(D:ExteriorData I) (z:Z (V:=V)) t,t≥B→
      ∀(b₀:Flag (H:=H)→I→ℝ), (∀c i,|b₀ c i|≤1)→∀(ρ:Flag (H:=H)→ℝ), (∀c,0≤ρ c)→
      (∀c,ρ c≤Real.exp (J*(1+B)))→
      bulk Q b H.grade z.1 (R.realized L ε D t b₀ ρ) (ray D t)<ε*R.rareGap L z (ray D t):=by
  let A:=K+6+2*J
  obtain ⟨N,pN,comp⟩:=Analytic.poly_exp_uniform 0 bounds.positive.le (mul_pos ep hc) (show 0<M-A by dsimp [A];linarith)
  refine ⟨max T N,pN.trans (le_max_right _ _),?_⟩
  intro B hB D z t ht b₀ bb ρ nn cap
  have tN:=(le_max_right T N).trans (hB.trans ht)
  have tT:=(le_max_left T N).trans (hB.trans ht)
  have h:=comp t tN A 0 (by dsimp [A];linarith)
  simp only [pow_zero,mul_one,add_zero,add_sub_cancel] at h
  have bound:=R.realized_target_bound bounds tilt jb (pN.trans ((le_max_right T N).trans hB)) b₀ bb D z t ht ρ nn cap
  calc
    _ ≤ K*Real.exp (t*A):=bound
    _ < (ε*c)*Real.exp (t*M):=by convert h using 1 <;> ring_nf
    _ ≤ ε*R.rareGap L z (ray D t):=by
      rw [mul_assoc];exact mul_le_mul_of_nonneg_left (sur D z t tT) ep.le

end Release007.Graded.RareAtlas
#print axioms Release007.Graded.RareAtlas.realized_target_bound
#print axioms Release007.Graded.RareAtlas.realized_tail