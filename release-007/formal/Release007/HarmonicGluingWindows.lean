import Release007.HarmonicGluingCollars
import Release007.HarmonicGluingStableOrders
import Release007.AnalyticPhysicalMix
/-! # Compact-away and signed-vertex windows for the true physical flag score
All quantities are evaluated at the actual perturbed reserve; the radii are
independent of a later (larger) finite truncation B. -/
noncomputable section
open Set Filter
open scoped Topology BigOperators
namespace Release007.Graded.RareAtlas
open StrictRaw Harmonic RawFlagTable GluingStability
variable {I X Y G:Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype X] [Fintype Y] [AddCommGroup G] [DecidableEq G]
variable {p:Table I X} {q:Table I Y} {a:X→G} {b:Y→G} {H:Flags I G} {V:Finset G}
variable (R:RareAtlas p q a b H V)
def mixedProfile {n:ℕ} (e:Fin (n+1)≃I) (H:Flags I G) (δ:ℝ) (c:Fin H.count) (α:I→ℝ):ℝ:=
  Analytic.Chart.mixed e (fun i=>H.block i c) δ α

structure WindowMargins {n:ℕ} (e:Fin (n+1)≃I) (L ε δ ρ κ η B:ℝ):Prop where
  rho_pos:0<ρ
  protected_radius:ρ≤δ/2
  jet_pos:0<κ
  away_pos:0<η
  center:∀(z:RareAtlas.Z (V:=V)),TightSector p q a b H z.1→∀α,Central α→(∀i,α i≤1-ρ)→
     R.formal L ε (mixedProfile e H δ) z α < -η
  ext:∀(z:RareAtlas.Z (V:=V)) (D:ExteriorData I) t,ρ≤t→t≤B→η<R.formal L ε (mixedProfile e H δ) z (ray D t)
  nearDeficit:∀(z:RareAtlas.Z (V:=V)),AllDeficit p q a b H z.1→∀(D:ExteriorData I) t,|t|≤ρ→κ<R.centerFormal L z (ε,ray D t)
  nearMatched:∀(z:RareAtlas.Z (V:=V)),TightSector p q a b H z.1→∀(D:ExteriorData I) t,|t|≤ρ→
    κ<deriv (fun u=>R.centerFormal L z (ε,ray D u)) t

theorem ray_eq_out (D:ExteriorData I) (t:ℝ):ray D t=Analytic.Chart.out D t:=by
  funext j
  by_cases e:j=D.apex
  · subst j;simp [ray,Analytic.vertex,ExteriorLayout.spike,Analytic.Chart.out_apex,D.zero_apex]
  · simp [ray,Analytic.vertex,ExteriorLayout.spike,Analytic.Chart.out_other D t e,e]

theorem sectorProfile_grades (P:Table I X) (a:X→G) (H:Flags I G) (t:G) (α:I→ℝ) (F:Fin H.count→ℝ):
    sectorProfile P a H t α F=∑c,gradeMoment P a (t-H.grade c) α*F c:=by
  change (∑z:Occ a H.grade t,Real.exp (score α P z.val.1)*F z.val.2)=_
  rw [occ_sum_flag (V:=fun (x:X) (c:Fin H.count)=>Real.exp (score α P x)*F c)]
  apply Finset.sum_congr rfl;intro c _
  unfold gradeMoment;rw [Finset.sum_mul]
  apply Finset.sum_congr rfl;intro x _
  by_cases hh:a x=t-H.grade c <;> simp only [hh,if_true,if_false,zero_mul]

theorem formal_profile_congr (L ε:ℝ) (M N:Fin H.count→(I→ℝ)→ℝ) (z:RareAtlas.Z (V:=V)) (α:I→ℝ) (h:∀c,M c α=N c α):
    R.formal L ε M z α=R.formal L ε N z α:=by simp only [formal,idealRatio,h]

theorem sector_zero_formula {n:ℕ} (e:Fin (n+1)≃I) (δ L:ℝ) (z:RareAtlas.Z (V:=V)) (α:I→ℝ):
    R.formal L 0 (mixedProfile e H δ) z α =
       sectorProfile p a H z.1 α (flagsMixed e H δ α)-sectorProfile q b H z.1 α (flagsMixed e H δ α):=by
  rw [R.formal_zero,sectorProfile_grades,sectorProfile_grades,←Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun c _=>sub_mul ..)

theorem inward_ray (α:I→ℝ) (hc:Central α) (i:I):∃D:ExteriorData I,D.apex=i ∧ α=ray D (-(1-α i)):=by
  let τ:=1-α i
  have hτ:0<τ:=simplex_gap_pos α hc i
  let w:I→ℝ:=fun j=>(α j-Analytic.vertex i j*α i)/τ
  have wp(j:I):0≤w j:=by
    by_cases h:j=i
    · subst j;simp [w,Analytic.vertex]
    · simpa [w,Analytic.vertex,h] using div_nonneg (hc.1.1 j) hτ.le
  have ws:∑j,w j=1:=by
    simp only [w,←Finset.sum_div,Finset.sum_sub_distrib,←Finset.sum_mul,Analytic.vertex_sum,one_mul,hc.1.2,τ]
    exact div_self hτ.ne'
  let D:ExteriorData I:=⟨i,w,wp,ws,by simp [w,Analytic.vertex]⟩
  refine ⟨D,rfl,?_⟩
  funext j
  change α j = Analytic.vertex i j+(-τ)*(Analytic.vertex i j-w j)
  dsimp [w]
  field_simp [hτ.ne'];dsimp [τ];ring

theorem central_two (α:I→ℝ) (hc:Central α):∃i j:I,i≠j ∧ 0<α i ∧ 0<α j:=by
  classical
  have pe (s:Finset I) (h:0<∑i∈s,α i):∃i∈s,0<α i:=by
    by_contra! h'
    exact (not_le_of_gt h) (Finset.sum_nonpos h')
  obtain ⟨i,_,ip⟩:=pe Finset.univ (show 0<∑i,α i by rw [hc.1.2];norm_num)
  have hgap:=simplex_gap_pos α hc i
  have erase:=Finset.add_sum_erase Finset.univ α (Finset.mem_univ i)
  rw [hc.1.2] at erase
  have hh:0<∑j∈Finset.univ.erase i,α j:=by linarith
  obtain ⟨j,hj,jp⟩:=pe _ hh
  exact ⟨i,j,Ne.symm (Finset.mem_erase.mp hj).1,ip,jp⟩

end Release007.Graded.RareAtlas
#print axioms Release007.Graded.RareAtlas.inward_ray
