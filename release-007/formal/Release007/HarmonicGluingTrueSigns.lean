import Release007.HarmonicGluingWindows
import Release007.InductionRareFormalAdapter
import Release007.InductionRareQuantumTail
/-! # The actual unperturbed common flag profile has all required test signs.
The cutoff width is chosen before the atlas scale L or the sample window B. -/
noncomputable section
open Set Filter
open scoped Topology BigOperators
namespace Release007.Graded.RareAtlas
open StrictRaw Harmonic RawFlagTable GluingStability Analytic.Chart
variable {I X Y G:Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype X] [Fintype Y] [AddCommGroup G] [DecidableEq G]
variable {p:Table I X} {q:Table I Y} {a:X→G} {b:Y→G} {H:Flags I G} {V:Finset G}
variable (R:RareAtlas p q a b H V)

theorem center_zero_vertex (L:ℝ) (z:RareAtlas.Z (V:=V)) (hp:Positive p) (hq:Positive q) (i:I):
    R.centerFormal L z (0,Analytic.vertex i)=occMass p a H i z.1-occMass q b H i z.1:=by
  rw [R.center_zero,vertex_eq_single,center_vertex p hp,center_vertex q hq]

structure GoodWidth (p:Table I X) (q:Table I Y) (a:X→G) (b:Y→G) (H:Flags I G) (V:Finset G) (δ:ℝ):Prop where
  pos:0<δ
  small:δ≤1/4
  center:∀(z:RareAtlas.Z (V:=V)) (D:ExteriorData I) t,0<t→t≤2*δ→
    trueCenter q b H z.1 (out D t)<trueCenter p a H z.1 (out D t)

include R in
theorem good_width (hp:Positive p) (hq:Positive q)
    (sig:∀z:RareAtlas.Z (V:=V),AllDeficit p q a b H z.1 ∨
      (TightSector p q a b H z.1 ∧ ∀i j:I,i≠j→StrictPair p q a b H i j z.1)):
    ∃δ:ℝ,GoodWidth p q a b H V δ:=by
  obtain ⟨r,hr,κ,hκ,HH⟩:=R.collars 0 hp hq sig
  let δ:=min (r/4) (1/4)
  have dp:0<δ:=lt_min (by positivity) (by norm_num)
  refine ⟨δ,dp,min_le_right _ _,?_⟩
  intro z D t ht hm
  have tr:t<r:=by linarith only [hm,min_le_left (r/4) (1/4:ℝ),hr,(show δ=min (r/4) (1/4) by rfl)]
  have ti:t∈Ioo (-r) r:=⟨by linarith,tr⟩
  have oi:(0:ℝ)∈Ioo (-r) r:=⟨by linarith,hr⟩
  suffices hh:0<R.centerFormal 0 z (0,ray D t) by rw [R.center_zero,ray_eq_out] at hh;exact sub_pos.mp hh
  rcases HH z D.apex with ⟨_,h⟩|⟨matchMass,h⟩
  · exact hκ.trans (h 0 (by simpa using hr) D rfl t ti)
  · have e:= (h 0 (by simpa using hr) D rfl).1 oi ti ht
    have ini:ray D 0=Analytic.vertex D.apex:=by simp [ray]
    simpa only [ini,R.center_zero_vertex 0 z hp hq,matchMass D.apex,sub_self] using e

theorem mixed_pos {n:ℕ} (e:Fin (n+1)≃I) {δ:ℝ} (width:GoodWidth p q a b H V δ)
    (L:ℝ) (hp:Positive p) (hq:Positive q) (z:RareAtlas.Z (V:=V)) (hQ:quantumSector p q a b H z.1)
    (sig:AllDeficit p q a b H z.1 ∨ ∀i j:I,i≠j→StrictPair p q a b H i j z.1)
    (D:ExteriorData I) (t:ℝ) (ht:0<t):0<R.formal L 0 (mixedProfile e H δ) z (ray D t):=by
  rw [R.sector_zero_formula,ray_eq_out]
  exact sub_pos.mpr (sector_mixed_positive e p q hp hq a b H z.1 hQ sig width.pos (width.center z) D ht)

theorem mixed_center_sign {n:ℕ} (e:Fin (n+1)≃I) {δ:ℝ} (hd:0<δ) (L:ℝ) (hp:Positive p) (hq:Positive q)
    (z:RareAtlas.Z (V:=V)) (hQ:quantumSector p q a b H z.1) (ht:TightSector p q a b H z.1)
    (pairs:∀i j:I,i≠j→StrictPair p q a b H i j z.1) (α:I→ℝ) (hc:Central α):
    R.formal L 0 (mixedProfile e H δ) z α<0:=by
  have same (c:Fin H.count):mixedProfile e H δ c α=centerProfile H c α:=mixed_center e _ hd α (fun j=>by linarith [(mem_Icc_of_mem_stdSimplex hc.1 j).2])
  rw [R.formal_profile_congr L 0 _ _ z α same]
  change R.centerFormal L z (0,α)<0
  rw [R.center_zero,sub_neg]
  obtain ⟨i,j,ij,ip,jp⟩:=central_two α hc
  exact trueCenter_strict p q hp hq a b H z.1 hQ ht α hc.1.1 hc.1.2 i j ip jp (pairs i j ij).1

theorem mixed_cont_on_plane {n:ℕ} (e:Fin (n+1)≃I) {δ:ℝ} (hd:0<δ) (c:Fin H.count) (K:Set (I→ℝ)) (hs:∀x∈K,∑i,x i=1):
    ContinuousOn (mixedProfile e H δ c) K:=by
  letI:Nonempty (Fin (H.dim c)):=⟨⟨0,H.dim_pos c⟩⟩
  exact fun x hx=>(mixed_contAt e (fun i=>H.block i c) (fun i=>H.faithful i c) hd (hs x hx)).continuousWithinAt

end Release007.Graded.RareAtlas
#print axioms Release007.Graded.RareAtlas.good_width
#print axioms Release007.Graded.RareAtlas.mixed_center_sign
