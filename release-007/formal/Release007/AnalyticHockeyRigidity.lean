import Release007.AnalyticHockeyJets
import Release007.InductionFrenkel
/-! # Unconditional faithful all-order KL rigidity for the alternate profile
References the checked matrix proof of the Frenkel identity. Equality at any
one real order forces equality of all binary testing curves, hence all orders,
hence the raw trace and the true raw Umegaki derivative. TNI, not just TP. -/
noncomputable section
open Matrix Set Filter MeasureTheory
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology
namespace Release007.Analytic.Hockey
open QuantumHinge Graded
variable {I:Type*} [Fintype I] [DecidableEq I] [Nonempty I]

theorem frenkelLog_eq_rawKL {A B:Mat I} (ha:A.PosDef) (hb:B.PosDef) : frenkelLog A B=Graded.rawKL A B:=by
  rw [frenkelLog_eq ha hb,(Induction.Frenkel.faithful_identity ha hb).2.2]
  simp only [curve_eq ha.1 hb.1,curve_eq hb.1 ha.1,add_assoc]

theorem order_one_raw {A B:Mat I} (ha:A.PosDef) (hb:B.PosDef) {J:Type*} {l:Filter J}
    (t:J→ℝ) (ht:∀j,0<t j) (T:Tendsto t l (𝓝 0)) :
    Tendsto (fun j=>(moment (t j) A B-A.trace.re)/t j) l (𝓝 (Graded.rawKL A B)):=by
  let S: Set (Mat I):={B}
  letI : CompactSpace S:=isCompact_iff_compactSpace.mp (isCompact_singleton (x:=B))
  let b:S:=⟨B,mem_singleton _⟩
  letI : Nonempty S:=⟨b⟩
  have h (x:S):(x:Mat I).PosDef:=by obtain ⟨x,hx⟩:=x;change x=B at hx;simpa [hx] using hb
  rw [←frenkelLog_eq_rawKL ha hb]
  exact moment_jet_on_support h ha (B:=fun _=>b) ht T tendsto_const_nhds

variable {S G Z W:Type*} [Fintype Z] [Fintype W]

theorem equal_all_orders_trace_KL (H:Flags S G) (src:Z→Fin H.count) (dst:W→Fin H.count)
    (A B:(z:Z)→Operator (Fin (H.dim (src z)))) (C D:(w:W)→Operator (Fin (H.dim (dst w))))
    (hA:∀z,(A z).PosDef) (hB:∀z,(B z).PosDef) (hC:∀w,(C w).PosDef) (hD:∀w,(D w).PosDef)
    (e:∀s>0,(∑w,curve (C w) (D w) s)=∑z,curve (A z) (B z) s) :
    (∑w,(C w).trace.re)=(∑z,(A z).trace.re) ∧
      (∑w,Graded.rawKL (C w) (D w))=∑z,Graded.rawKL (A z) (B z) :=by
  classical
  letI (z:Z):Nonempty (Fin (H.dim (src z))):=⟨⟨0,H.dim_pos _⟩⟩
  letI (w:W):Nonempty (Fin (H.dim (dst w))):=⟨⟨0,H.dim_pos _⟩⟩
  let f:=fun z s=>curve (A z) (B z) s
  let g:=fun w s=>curve (C w) (D w) s
  have af (z:Z):Admissible (f z):=curve_admissible (hA z) (hB z)
  have ag (w:W):Admissible (g w):=curve_admissible (hC w) (hD w)
  have sub:Ioi (0:ℝ)⊆{s| (∑w,g w s)=∑z,f z s}:=fun s hs=>e s hs
  have he:=closure_minimal sub (isClosed_eq (admissible_sum g ag).cont (admissible_sum f af).cont)
    (show (0:ℝ)∈closure (Ioi 0) by simp)
  have mass:(∑w,(C w).trace.re)=∑z,(A z).trace.re:=by
    change (∑w,curve (C w) (D w) 0)=∑z,curve (A z) (B z) 0 at he
    simpa only [curve_zero (hC _) (hD _),curve_zero (hA _) (hB _)] using he
  refine ⟨mass,?_⟩
  have all (r:ℝ) (hr:0<r):(∑w,moment r (C w) (D w))=∑z,moment r (A z) (B z):=by
    change (∑w,mellin r (g w))=∑z,mellin r (f z)
    rw [←mellin_sum g ag hr,←mellin_sum f af hr]
    apply congrArg (fun q:ℝ=>r*(1+r)*q)
    apply integral_congr_ae
    filter_upwards with x;unfold weight
    exact congrArg (fun q:ℝ=>Real.exp (r*x)*q) (e _ (Real.exp_pos _))
  let t (n:ℕ):ℝ:=1/(n+1:ℝ)
  have ht (n:ℕ):0<t n:=by dsimp [t];positivity
  have T:Tendsto t atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  have inp:=tendsto_finset_sum Finset.univ (fun z _=>order_one_raw (hA z) (hB z) t ht T)
  have out:=tendsto_finset_sum Finset.univ (fun w _=>order_one_raw (hC w) (hD w) t ht T)
  apply tendsto_nhds_unique out
  apply inp.congr'
  filter_upwards with n
  simp only [←Finset.sum_div,Finset.sum_sub_distrib,all _ (ht n),mass]

theorem blocks_strict (H:Flags S G) (src:Z→Fin H.count) (dst:W→Fin H.count) {r:ℕ}
    (K:HKraus H src dst r) (hk:HTNI H src dst K)
    (A B:(z:Z)→Operator (Fin (H.dim (src z)))) (C D:(w:W)→Operator (Fin (H.dim (dst w))))
    (hA:∀z,(A z).PosDef) (hB:∀z,(B z).PosDef) (hC:∀w,(C w).PosDef) (hD:∀w,(D w).PosDef)
    (mapA:HMaps H src dst K A C) (mapB:HMaps H src dst K B D) {t:ℝ} (ht:0<t)
    (gap:(∑w,(C w).trace.re)<∑z,(A z).trace.re ∨ (∑w,Graded.rawKL (C w) (D w))<∑z,Graded.rawKL (A z) (B z)) :
    (∑w,moment t (C w) (D w))<∑z,moment t (A z) (B z):=by
  obtain ⟨le,eq⟩:=blocks_dpi H src dst K hk A B C D hA hB hC hD mapA mapB ht
  refine lt_of_le_of_ne le fun E=>?_
  have tie:=equal_all_orders_trace_KL H src dst A B C D hA hB hC hD (eq E)
  exact gap.elim (fun h=>h.ne tie.1) (fun h=>h.ne tie.2)

#print axioms frenkelLog_eq_rawKL
#print axioms order_one_raw
#print axioms equal_all_orders_trace_KL
#print axioms blocks_strict
end Release007.Analytic.Hockey