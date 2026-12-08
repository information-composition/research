import Release007.InductionRareEnvelope
/-! First global cutoff (formal profile). Row-budget errors on both sides
are O(ε) separately. The *same* finite cutoff works for every positive ε
smaller than the budget threshold; it is chosen before ε. -/
noncomputable section
namespace Release007.Graded.RareAtlas
open StrictRaw Harmonic RareBounds
open scoped BigOperators
set_option maxHeartbeats 1000000
variable {I X Y G:Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype X] [Fintype Y] [AddCommGroup G] [DecidableEq G]
variable {P:Table I X} {Q:Table I Y} {a:X→G} {b:Y→G} {H:Flags I G} {V:Finset G}
variable (R:RareAtlas P Q a b H V)
abbrev Flag:=Fin H.count
def corrected (L ε:ℝ) (f:Flag (H:=H)→ℝ) (α:I→ℝ) (c:Flag (H:=H)):ℝ:=f c*Real.exp (dot α (R.tilt L ε c))
def formalGap (F:Profile I (Flag (H:=H))) (L ε:ℝ) (z:Z (V:=V)) (D:ExteriorData I) (t:ℝ):ℝ:=
  bulk P a H.grade z.1 (R.corrected L ε (F D t) (ray D t)) (ray D t)-
  bulk Q b H.grade z.1 (R.corrected L ε (F D t) (ray D t)) (ray D t)+ε*R.rareGap L z (ray D t)

/-- Both the reserve and every constants' dependence are explicit; only the
nonnegative original quantum-profile inequality is needed outside the compact. -/
theorem formal_tail (F:Profile I (Flag (H:=H))) {L M c K η T:ℝ}
    (bounds:BulkBound P Q a b H.grade (traceTable H) F K)
    (ori:∀z:Z (V:=V),∀D t,t≥1→bulk Q b H.grade z.1 (F D t) (ray D t)≤bulk P a H.grade z.1 (F D t) (ray D t))
    (sur:∀(D:ExteriorData I) (z:Z (V:=V)) t,t≥T→c*Real.exp (t*M)≤R.rareGap L z (ray D t))
    (hm:K+2<M) (hc:0<c) (hn:0≤η):
    ∃T₀:ℝ,1≤T₀ ∧ ∀ε:ℝ,0<ε→η*ε≤1→(∀i c,|R.tilt L ε c i|≤η*ε)→
      ∀(D:ExteriorData I) (z:Z (V:=V)) t,t≥T₀→0<R.formalGap F L ε z D t:=by
  let U:=2*η*Real.exp 1*K
  have u0:0≤U:=by dsimp [U];positivity [bounds.positive.le]
  obtain ⟨N,pN,compare⟩:=Analytic.poly_exp_uniform 1 (show 0≤2*U by linarith) hc (show 0<M-(K+2) by linarith)
  refine ⟨max T N,pN.trans (le_max_right _ _),?_⟩
  intro ε ep hs small D z t ht
  have tl:T≤t:=(le_max_left _ _).trans ht
  have tn:N≤t:=(le_max_right _ _).trans ht
  have ot:1≤t:=pN.trans tn
  have nn:0≤t:=zero_le_one.trans ot
  let α:=ray D t
  let f:=F D t
  let f':=R.corrected L ε f α
  let E:=ε*(2*η*Real.exp 1)*(1+t)*Real.exp (2*t)
  have pE:0≤E:=by dsimp [E];positivity
  have eh(i:Fin H.count):|Real.exp (dot α (R.tilt L ε i))-1|≤E:=
    R.tilt_error ep.le hn hs small D t nn i
  let p:=bulk P a H.grade z.1 f α
  let q:=bulk Q b H.grade z.1 f α
  let p':=bulk P a H.grade z.1 f' α
  let q':=bulk Q b H.grade z.1 f' α
  have pe:|p'-p|≤E*p:=bulk_perturb _ _ _ _ _ _ (bounds.flag _ _ ot) _ E eh
  have qe:|q'-q|≤E*q:=bulk_perturb _ _ _ _ _ _ (bounds.flag _ _ ot) _ E eh
  have capP:p≤K*Real.exp (t*K):=bounds.source _ _ ot _
  have capQ:q≤K*Real.exp (t*K):=bounds.target _ _ ot _
  have factor:E*(K*Real.exp (t*K))=ε*(U*(1+t)*Real.exp (t*(K+2))):=by
    rw [show t*(K+2)=2*t+t*K by ring,Real.exp_add];dsimp [E,U];ring
  have pe':|p'-p|≤ε*(U*(1+t)*Real.exp (t*(K+2))):=pe.trans ((mul_le_mul_of_nonneg_left capP pE).trans_eq factor)
  have qe':|q'-q|≤ε*(U*(1+t)*Real.exp (t*(K+2))):=qe.trans ((mul_le_mul_of_nonneg_left capQ pE).trans_eq factor)
  have hh:=compare t tn (K+2) 0 (by linarith)
  simp only [pow_one,add_zero,add_sub_cancel] at hh
  have hh': ε*(2*U*(1+t)*Real.exp (t*(K+2)))<ε*(c*Real.exp (t*M)):=by
    apply mul_lt_mul_of_pos_left _ ep
    convert hh using 1 <;> ring_nf
  have rare:=mul_le_mul_of_nonneg_left (sur D z t tl) ep.le
  have orig:q≤p:=ori z D t ot
  change 0<p'-q'+ε*R.rareGap L z α
  linarith only [(abs_le.mp pe').1,(abs_le.mp qe').2,hh',rare,orig]

end Release007.Graded.RareAtlas
#print axioms Release007.Graded.RareAtlas.formal_tail
