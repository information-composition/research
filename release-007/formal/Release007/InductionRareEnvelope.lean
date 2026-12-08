import Release007.InductionRareBulk

/-! One-column coarse bulk. A finite, uniform linear upper bound on log of
the genuine profile ratio to the trace monomial suffices. It fixes all
exponential slopes *before* choosing the large rare translation. -/
noncomputable section
namespace Release007.Graded.RareBounds
open StrictRaw Harmonic
open scoped BigOperators
set_option maxHeartbeats 850000
variable {I X Y C G:Type} [Fintype I] [DecidableEq I] [Fintype C] [Fintype X] [Fintype Y] [AddCommGroup G] [DecidableEq G]
abbrev Profile (I C:Type) [Fintype I]:=ExteriorData I→ℝ→C→ℝ
def baseline (h:Table I C) (D:ExteriorData I) (t:ℝ) (c:C):ℝ:=Real.exp (score (ray D t) h c)

/-- Genuine approximation request. It refers only to the physical flags,
not the rare tables, the later ε, the truncation cutoff, or a chosen polynomial. -/
def RatioBound (F:Profile I C) (h:Table I C) (K:ℝ):Prop:=
  ∀D t,t≥1→∀c,0<F D t c ∧ |Real.log (F D t c/baseline h D t c)|≤K*(1+t)

/-- A single pre-translation constant bounds each uncorrected physical bulk
and the one-column classical target, on every occupied sector simultaneously. -/
structure BulkBound (p:Table I X) (q:Table I Y) (a:X→G) (b:Y→G) (d:C→G) (h:Table I C) (F:Profile I C) (K:ℝ):Prop where
  positive:0<K
  flag:∀D t,t≥1→∀c,0≤F D t c
  source:∀D t,t≥1→∀z,bulk p a d z (F D t) (ray D t)≤K*Real.exp (t*K)
  target:∀D t,t≥1→∀z,bulk q b d z (F D t) (ray D t)≤K*Real.exp (t*K)
  traceTarget:∀D t,t≥1→∀z,bulk q b d z (baseline h D t) (ray D t)≤K*Real.exp (t*K)

theorem mono_envelope {u M t:ℝ} (z:0≤u) (h:u≤M) (t0:0≤t):
    u*Real.exp (t*u)≤M*Real.exp (t*M):=by
  exact mul_le_mul h (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h t0)) (Real.exp_pos _).le (z.trans h)

theorem bounds_of_ratio (p:Table I X) (q:Table I Y) (a:X→G) (b:Y→G) (d:C→G) (h:Table I C) (F:Profile I C)
    {c:ℝ} (hc:0≤c) (hb:RatioBound F h c):∃K:ℝ,BulkBound p q a b d h F K:=by
  obtain ⟨U,hU,hu⟩:=atom_bound h
  let v:=1+U+2*c
  have hv:1≤v:=by dsimp [v];linarith
  have h0:0≤v:=zero_le_one.trans hv
  have trace(D:ExteriorData I) (t:ℝ) (ht:1≤t) (i:C):0≤baseline h D t i ∧ baseline h D t i≤v*Real.exp (t*v):=by
    have lo:U≤v:=by dsimp [v];linarith
    have e:=hu D t ht i
    have eh:=mul_le_mul hv (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left lo (zero_le_one.trans ht))) (Real.exp_pos _).le h0
    exact ⟨(Real.exp_pos _).le,e.trans (by simpa only [one_mul] using eh)⟩
  have flag(D:ExteriorData I) (t:ℝ) (ht:1≤t) (i:C):0≤F D t i ∧ F D t i≤v*Real.exp (t*v):=by
    obtain ⟨hp,range⟩:=hb D t ht i
    have ez:=Real.exp_le_exp.mpr ((le_abs_self _).trans range)
    have bp:0<baseline h D t i:=Real.exp_pos _
    rw [Real.exp_log (div_pos hp bp)] at ez
    have pez:=(div_le_iff₀ bp).1 ez
    refine ⟨hp.le,pez.trans ?_⟩
    calc
      _ ≤ Real.exp (c*(1+t))*Real.exp (t*U):=mul_le_mul_of_nonneg_left (hu D t ht i) (Real.exp_pos _).le
      _ ≤ Real.exp (t*v):=by rw [←Real.exp_add];apply Real.exp_le_exp.mpr;dsimp [v];nlinarith [mul_nonneg (sub_nonneg.mpr ht) hc]
      _ ≤ v*Real.exp (t*v):=by simpa only [one_mul] using mul_le_mul_of_nonneg_right hv (Real.exp_pos (t*v)).le
  obtain ⟨A,pa,src⟩:=bulk_envelope p a d F v h0 flag
  obtain ⟨B,pb,tgt⟩:=bulk_envelope q b d F v h0 flag
  obtain ⟨C,pc,tr⟩:=bulk_envelope q b d (baseline h) v h0 trace
  let K:=A+B+C
  have ka:A≤K:=by dsimp [K];linarith
  have kb:B≤K:=by dsimp [K];linarith
  have kc:C≤K:=by dsimp [K];linarith
  exact ⟨K,⟨pa.trans_le ka,fun D t ht i=>(hb D t ht i).1.le,
    fun D t ht z=>(src D t ht z).2.trans (mono_envelope pa.le ka (zero_le_one.trans ht)),
    fun D t ht z=>(tgt D t ht z).2.trans (mono_envelope pb.le kb (zero_le_one.trans ht)),
    fun D t ht z=>(tr D t ht z).2.trans (mono_envelope pc.le kc (zero_le_one.trans ht))⟩⟩

end Release007.Graded.RareBounds
#print axioms Release007.Graded.RareBounds.bounds_of_ratio