import Release007.HarmonicGluingWindows
import Release007.AnalyticCompactProfile
import Release007.InductionRareScalarWindow
/-! # Transfer from true uniform value/derivative margins to every test of the physical finite bank
The equality at matched vertices is exact, not an error estimate. Inward and
outward orders use the same increasing one-dimensional function through zero. -/
noncomputable section
open Set Filter
open scoped Topology BigOperators
namespace Release007.Graded.RareAtlas
open StrictRaw Harmonic RawFlagTable GluingStability Analytic.Chart
variable {I X Y G:Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype X] [Fintype Y] [AddCommGroup G] [DecidableEq G]
variable {p:Table I X} {q:Table I Y} {a:X→G} {b:Y→G} {H:Flags I G} {V:Finset G}
variable (R:RareAtlas p q a b H V)
theorem ray_safe (D:ExteriorData I) {δ B ρ t:ℝ} (dp:0<δ) (ds:δ≤1) (rh:ρ≤δ/2) (hB:1≤B) (ht:|t|≤ρ):
    ray D t∈safeRegion I δ B:=by
  rw [ray_eq_out]
  rcases le_or_gt 0 t with hp|hn
  · have tl:t≤ρ:=by simpa [abs_of_nonneg hp] using ht
    refine ⟨Or.inr ⟨D,t,⟨hp,by linarith⟩,rfl⟩,?_⟩
    intro i;by_cases h:i=D.apex
    · subst i;rw [out_apex];linarith
    · rw [out_other D t h];nlinarith [mul_nonneg hp (D.nonneg i)]
  · have tl:-t≤ρ:=by simpa [abs_of_neg hn] using ht
    have simpMem:out D t∈stdSimplex ℝ I:=by
      refine ⟨?_,out_sum D t⟩
      intro i;by_cases h:i=D.apex
      · subst i;rw [out_apex];linarith
      · rw [out_other D t h]; exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hn.le (D.nonneg i))
    exact ⟨Or.inl simpMem,fun i=>by linarith [(mem_Icc_of_mem_stdSimplex simpMem i).2]⟩

theorem center_agrees_safe {n:ℕ} (e:Fin (n+1)≃I) {δ B:ℝ} (hd:0<δ) {α:I→ℝ} (h:α∈safeRegion I δ B) (L ε:ℝ) (z:RareAtlas.Z (V:=V)):
   R.formal L ε (mixedProfile e H δ) z α=R.centerFormal L z (ε,α):=by
  apply R.formal_profile_congr
  intro c;apply mixed_center _ _ hd
  intro i;linarith [h.2 i]

theorem bank_vertex (L ε:ℝ) (he:0<ε) (hr:Positive (R.reserve L ε)) (Z:SampleBank I (Fin H.count))
    (z:RareAtlas.Z (V:=V)) (co:∀j,(R.k j z).Conserves) (hp:Positive p) (hq:Positive q) (i:I):
    R.effectiveProfile L ε Z z (Analytic.vertex i)=occMass p a H i z.1-occMass q b H i z.1:=by
  rw [←R.formal_vertex L ε he hr (centerProfile H) (fun c i=>center_vertex_profile c i) z co hp hq i]
  have one(c:Fin H.count):idealRatio (traceTable H) (centerProfile H) c (Analytic.vertex i)=1:=by
    rw [idealRatio,center_vertex_profile,score_vertex,Real.exp_log (traceTable_pos H i c),div_self (traceTable_pos H i c).ne']
  simp only [effectiveProfile,formal,unit_ratio_vertex,one]

def edgeData (i j:I) (ij:i≠j):ExteriorData I:=
 ⟨i,Analytic.vertex j,fun k=>by simp [Analytic.vertex];split <;> norm_num,Analytic.vertex_sum j,by simp [Analytic.vertex,ij]⟩
theorem edge_eq_ray (i j:I) (ij:i≠j) (s:ℝ):edge i j s=ray (edgeData i j ij) (-s):=by
  funext k
  change Analytic.vertex i k+s*(Analytic.vertex j k-Analytic.vertex i k)=
     Analytic.vertex i k+(-s)*(Analytic.vertex i k-Analytic.vertex j k)
  ring

theorem transfer_window {n:ℕ} {p:Table (Fin (n+1)) X} {q:Table (Fin (n+1)) Y} {H:Flags (Fin (n+1)) G}
    (A:RareAtlas p q a b H V) (e:Fin (n+1)≃Fin (n+1)) {δ ρ κ η L ε B:ℝ} (dp:0<δ) (ds:δ≤1) (hB:1≤B)
    (he:0<ε) (hr:Positive (A.reserve L ε)) (Z:SampleBank (Fin (n+1)) (Fin H.count))
    (co:∀j z,(A.k j z).Conserves) (hp:Positive p) (hq:Positive q)
    (cs:∀z:RareAtlas.Z (V:=V),AllDeficit p q a b H z.1 ∨ TightSector p q a b H z.1)
    (W:A.WindowMargins e L ε δ ρ κ η B)
    (hv:∀(z:RareAtlas.Z (V:=V)) α,α∈cutoff (Fin (n+1)) B→
      |A.effectiveProfile L ε Z z α-A.formal L ε (mixedProfile e H δ) z α|<min κ η)
    (hj:∀(z:RareAtlas.Z (V:=V)) (D:ExteriorData (Fin (n+1))) t,|t|≤ρ→
      |deriv (fun u=>A.effectiveProfile L ε Z z (ray D u)) t-deriv (fun u=>A.centerFormal L z (ε,ray D u)) t|<min κ η):
    WindowSigns A L ε B Z:=by
  intro z
  let f (D:ExteriorData (Fin (n+1))) (t:ℝ):=A.effectiveProfile L ε Z z (ray D t)
  have start(D:ExteriorData (Fin (n+1))) (mt:TightSector p q a b H z.1):f D 0=0:=by
    simp only [f,ray,zero_smul,add_zero,A.bank_vertex L ε he hr Z z (fun j=>co j z) hp hq,mt D.apex,sub_self]
  have der(D:ExteriorData (Fin (n+1))) (mt:TightSector p q a b H z.1) (t:ℝ) (ht:|t|≤ρ):0<deriv (f D) t:=by
    have hdy:=W.nearMatched z mt D t ht
    have hdiff: - (min κ η)<deriv (f D) t-deriv (fun u=>A.centerFormal L z (ε,ray D u)) t:=(abs_lt.mp (hj z D t ht)).1
    linarith only [hdy,hdiff,min_le_left κ η]
  have mono(D:ExteriorData (Fin (n+1))) (mt:TightSector p q a b H z.1):StrictMonoOn (f D) (Icc (-ρ) ρ):=by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..)
    · exact fun t ht=>(differentiableAt_of_deriv_ne_zero (der D mt t (abs_le.mpr ht)).ne').continuousAt.continuousWithinAt
    · exact fun t ht=>der D mt t (abs_le.mpr (show t∈Icc (-ρ) ρ from interior_subset ht))
  have h0:(0:ℝ)∈Icc (-ρ) ρ:=⟨neg_nonpos.mpr W.rho_pos.le,W.rho_pos.le⟩
  constructor
  · intro D t ht tb
    by_cases hρ:ρ≤t
    · have dif:= (abs_lt.mp (hv z _ (Or.inr ⟨D,t,⟨ht.le,tb⟩,(ray_eq_out D t).symm⟩))).1
      linarith only [W.ext z D t hρ tb,dif,min_le_right κ η]
    · have tiny:|t|≤ρ:=by rw [abs_of_pos ht];exact (lt_of_not_ge hρ).le
      rcases cs z with deficit|mt
      · have safe:=ray_safe D dp ds W.protected_radius hB tiny
        have dif:= (abs_lt.mp (hv z _ safe.1)).1
        rw [A.center_agrees_safe e dp safe] at dif
        linarith only [W.nearDeficit z deficit D t tiny,dif,min_le_left κ η]
      · simpa only [start D mt] using mono D mt h0 (abs_le.mp tiny) ht
  · intro mt
    constructor
    · intro α ha
      by_cases core:∀i,α i≤1-ρ
      · have dif:=(abs_lt.mp (hv z α (Or.inl ha.1))).2
        linarith only [dif,W.center z mt α ha core,min_le_right κ η]
      · push_neg at core;obtain ⟨i,hi⟩:=core
        obtain ⟨D,_,hray⟩:=inward_ray α ha i
        have gp:=simplex_gap_pos α ha i
        have ti:-(1-α i)∈Icc (-ρ) ρ:=by constructor <;> linarith [W.rho_pos]
        rw [hray]
        simpa only [start D mt] using mono D mt ti h0 (neg_neg_of_pos gp)
    · intro i j ij
      let D:=edgeData i j ij
      have d:=der D mt 0 (by simpa using W.rho_pos.le)
      have hf:= (differentiableAt_of_deriv_ne_zero d.ne').hasDerivAt
      have hn:HasDerivAt (fun s:ℝ=>-s) (-1) 0:=by simpa using (hasDerivAt_id (0:ℝ)).neg
      have c:=hf.comp_of_eq (0:ℝ) hn (neg_zero.symm)
      have eq:(fun s=>A.effectiveProfile L ε Z z (edge i j s))=(fun t=>f D (-t)):=funext (fun s=>congrArg _ (edge_eq_ray i j ij s))
      rw [eq];change deriv ((f D) ∘ (fun s:ℝ=>-s)) 0<0
      rw [c.deriv];simpa using d

end Release007.Graded.RareAtlas
#print axioms Release007.Graded.RareAtlas.transfer_window
