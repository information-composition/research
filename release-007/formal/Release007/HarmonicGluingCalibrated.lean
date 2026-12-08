import Release007.HarmonicGluingTropical
import Release007.HarmonicGluingPerFlag
import Release007.HarmonicGluingAtlas
/-! # Uniform tropical cost of the *real* corrected Bernstein bulk
Positive samples only multiply a column by a state-independent scalar. Therefore at
a sum-zero tropical direction their complete unknown shape vanishes exactly, leaving
the explicit row tilt. No bound on the number of Bernstein atoms is used. -/
noncomputable section
open scoped BigOperators Topology
namespace Release007.Graded.RawFlagTable
open StrictRaw Harmonic
variable {I C F X Y G:Type} [Fintype I] [DecidableEq I] [Fintype C] [Fintype F] [Nonempty F] [Fintype X] [Fintype Y]
    [AddCommGroup G] [DecidableEq G]

def tableSample (S:Table I F) (κ:C→F→ℝ) (c:C):Table I F:=fun i f=>κ c f*S i f
def calibrate (S:Table I F) (hs:Positive S) (κ:C→F→ℝ) (hk:∀c f,0<κ c f):RawFlagTable I C where
  label _:=F
  row c:=Analytic.corrected S (tableSample S κ c)
  pos c:=Analytic.corrected_pos _ _ (fun i f=>mul_pos (hk _ _) (hs _ _))
theorem calibrate_mass (S:Table I F) (hs:Positive S) (κ:C→F→ℝ) (hk:∀c f,0<κ c f) (c:C) (i:I):
    mass ((calibrate S hs κ hk).row c) i=mass S i:=
  Analytic.mass_corrected _ _ hs (fun i f=>mul_pos (hk c f) (hs i f)) i

def tilt (S:Table I F) (κ:C→F→ℝ) (c:C):I→ℝ:=Analytic.shift S (tableSample S κ c)
theorem effective_numerator_score (S:Table I F) (hs:Positive S) (κ:C→F→ℝ) (hk:∀c f,0<κ c f)
    (β:I→ℝ) (hβ:∑i,β i=0) (c:C) (f:F):
    score β (scale (recipMass S) ((calibrate S hs κ hk).row c)) f =
    score β (commonSpectator S) f+dot β (tilt S κ c):=by
  have hr:=recip_pos S hs
  simp only [score,scale,calibrate,Analytic.corrected,tableSample,commonSpectator,
    Real.log_mul (hr _).ne' (mul_pos (Real.exp_pos _) (mul_pos (hk _ _) (hs _ _))).ne',
    Real.log_mul (hr _).ne' (hs _ _).ne',Real.log_mul (Real.exp_pos _).ne' (mul_pos (hk _ _) (hs _ _)).ne',
    Real.log_mul (hk _ _).ne' (hs _ _).ne',Real.log_exp,mul_add,Finset.sum_add_distrib,←Finset.sum_mul,hβ,zero_mul,
    tilt,dot]
  ring

def scoreBudget (p:Table I X):ℝ:=∑i,∑x,|Real.log (p i x)|
theorem dir_component (D:ExteriorData I) (i:I):|dir D i|≤1:=
  (by simpa using norm_le_pi_norm (dir D) i : |dir D i|≤‖dir D‖).trans (norm_dir D)
theorem dir_score_bound (p:Table I X) (D:ExteriorData I) (x:X):score (dir D) p x≤scoreBudget p:=by
  unfold score scoreBudget
  apply Finset.sum_le_sum;intro i _
  calc
    _ ≤ |dir D i| * |Real.log (p i x)|:=by rw [←abs_mul];exact le_abs_self _
    _ ≤ |Real.log (p i x)|:=by simpa using mul_le_mul_of_nonneg_right (dir_component D i) (abs_nonneg (Real.log (p i x)))
    _ ≤ _:=Finset.single_le_sum (f:=fun z:X=>|Real.log (p i z)|) (fun j _=>abs_nonneg _) (Finset.mem_univ x)
theorem dir_dot_bound (w:I→ℝ) (D:ExteriorData I) (h:∀i,|w i|≤1):dot (dir D) w≤(Fintype.card I:ℝ):=by
  have e(i:I):dir D i*w i≤1:=(le_abs_self _).trans (by rw [abs_mul];exact (mul_le_mul (dir_component D i) (h i) (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
  simpa only [dot,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] using (Finset.sum_le_sum (s:=Finset.univ) (fun i _=>e i))

theorem score_split_budget (h h':Table I C) (D:ExteriorData I) (c:C) (hpos:Positive h) (hp':Positive h')
    (near:∀i,|Real.log (h' i c/h i c)|≤1):
    score (dir D) h' c≤scoreBudget h+(Fintype.card I:ℝ):=by
  have e:score (dir D) h' c=score (dir D) h c+dot (dir D) (fun i=>Real.log (h' i c/h i c)):=by
    simp only [score,dot,Real.log_div (hp' _ _).ne' (hpos _ _).ne',mul_sub,Finset.sum_sub_distrib];ring
  rw [e];exact add_le_add (dir_score_bound h D c) (dir_dot_bound _ D near)

def bulkBudget (q:Table I Y) (h:Table I C):ℝ:=scoreBudget q+scoreBudget h+2*(Fintype.card I:ℝ)
theorem true_bulk_bound (q:Table I Y) (hq:Positive q) (b:Y→G) (d:C→G) (t:G) (h h':Table I C) (hp:Positive h) (hp':Positive h')
    (S:Table I F) (hs:Positive S) (κ:C→F→ℝ) (hk:∀c f,0<κ c f)
    (near:∀c i,|Real.log (h' i c/h i c)|≤1) (nt:∀c i,|tilt S κ c i|≤1) (D:ExteriorData I):
    let B:=correctedBulk (single h' hp') (calibrate S hs κ hk) S hs
    ∀y:Occ b (flagGrades d B.label) t,∃f:F,score (dir D) (B.sector q b d t) y ≤score (dir D) (commonSpectator S) f+bulkBudget q h:=by
  intro B y
  let c:=y.val.2.1
  let f:F:=y.val.2.2.2
  refine ⟨f,?_⟩
  rw [sector_atom_score B q hq]
  have es:score (dir D) (B.row c) y.val.2.2=
      score (dir D) h' c+score (dir D) (scale (recipMass S) ((calibrate S hs κ hk).row c)) f:=by
    simp only [B,correctedBulk,score,single,product,f,c,
      Real.log_mul (hp' _ _).ne' (pos_scale _ _ (recip_pos S hs) ((calibrate S hs κ hk).pos _) _ _).ne',
      mul_add,Finset.sum_add_distrib]
  rw [show score (dir D) (B.row y.val.2.1) y.val.2.2=_ from es,effective_numerator_score S hs κ hk _ (dir_sum D)]
  unfold bulkBudget
  linarith [dir_score_bound q D y.val.1,score_split_budget h h' D c hp hp' (near c),dir_dot_bound _ D (nt c)]

end Release007.Graded.RawFlagTable
#print axioms Release007.Graded.RawFlagTable.true_bulk_bound
