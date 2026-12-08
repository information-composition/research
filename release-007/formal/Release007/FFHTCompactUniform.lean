import Mathlib.Topology.Compactness.Compact
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Ring
/-! # Uniformizing pointwise method-of-types certificates over compact sets
The time filter can be arbitrary. The event has a (point-dependent) whole
neighborhood on which it holds before we choose the common large sample size. -/
noncomputable section
open Set Filter
open scoped Topology
namespace Release007.StrictRaw.FFHT
theorem compact_eventually {E A:Type*} [TopologicalSpace E] (K:Set E) (hK:IsCompact K)
    (F:Filter A) (R:A→E→Prop)
    (h:∀x∈K,∃U∈𝓝 x,∀ᶠ n in F,∀z∈U,R n z):
    ∀ᶠ n in F,∀z∈K,R n z:=by
  classical
  choose U memU good using h
  obtain ⟨s,cover⟩:=hK.elim_nhds_subcover' U memU
  have finite:∀ᶠ n in F,∀x∈s,∀z∈U x.val x.property,R n z:=
    (Filter.eventually_all_finset s).mpr fun x _=>good x.val x.property
  filter_upwards [finite] with n hn
  intro z hz
  obtain ⟨x,hx,hit⟩:=Set.mem_iUnion₂.mp (cover hz)
  exact hn x hx z hit

theorem compact_uniform_atTop {E:Type*} [TopologicalSpace E] (K:Set E) (hK:IsCompact K)
    (R:ℕ→E→Prop) (h:∀x∈K,∃U∈𝓝 x,∃N:ℕ,∀n≥N,∀z∈U,R n z):
    ∀ᶠ n:ℕ in atTop,∀z∈K,R n z:=by
  apply compact_eventually K hK atTop R
  intro x hx
  obtain ⟨U,hU,N,hN⟩:=h x hx
  exact ⟨U,hU,eventually_atTop.mpr ⟨N,hN⟩⟩

theorem rpow_exp_tail (s c:ℝ) (hc:0<c):
    Tendsto (fun n:ℕ=>((n:ℝ)+1)^s*Real.exp (-c*(n:ℝ))) atTop (𝓝 0):=by
  have shift:Tendsto (fun n:ℕ=>(n:ℝ)+1) atTop atTop:=by
    simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one] using (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat 1)
  have raw:=(tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s c hc).comp shift
  have lim:Tendsto (fun n:ℕ=>(((n:ℝ)+1)^s*Real.exp (-c*((n:ℝ)+1)))*Real.exp c) atTop (𝓝 0):=by
    simpa only [zero_mul] using raw.mul_const (Real.exp c)
  refine lim.congr (fun n=>?_);rw [mul_assoc,←Real.exp_add];congr 2;ring

theorem poly_exp_tail (k:ℕ) (c:ℝ) (hc:0<c):
    Tendsto (fun n:ℕ=>((n:ℝ)+1)^k*Real.exp (-c*(n:ℝ))) atTop (𝓝 0):=by
  simpa only [Real.rpow_natCast] using rpow_exp_tail (k:ℝ) c hc

theorem eventually_poly_exp_lt (k:ℕ) {c δ:ℝ} (hc:0<c) (hd:0<δ):
    ∀ᶠ n:ℕ in atTop,((n:ℝ)+1)^k*Real.exp (-c*(n:ℝ))<δ:=
  (poly_exp_tail k c hc).eventually_lt_const hd

end Release007.StrictRaw.FFHT
#print axioms Release007.StrictRaw.FFHT.compact_uniform_atTop
#print axioms Release007.StrictRaw.FFHT.poly_exp_tail
