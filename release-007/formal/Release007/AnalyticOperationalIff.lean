import Release007.AnalyticClassicalEmbedding
import Release007.InductionHeadline

/-! Two public-facing iff statements with the easy direction witnessed by actual
rank-one Kraus operators. These propositions use literal finite instruments;
no oracle sets classify which transformations are allowed. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace Release007.Operational

variable {I X Y A V S:Type} [Fintype X] [Fintype Y] [Fintype A] [DecidableEq A]
variable [Fintype V] [Fintype S]
def rename (K:Kraus X Y V A) (e:S≃V):Kraus X Y S A:=fun x y s=>K x y (e s)

theorem rename_effect (K:Kraus X Y V A) (e:S≃V) (x:X):
    effect (rename K e) x=effect K x:=by
  apply Finset.sum_congr rfl;intro y _
  exact e.sum_comp (fun v=>(K x y v).conjTranspose*K x y v)

theorem rename_return (P:Table I X) (Q:Table I Y) (τ:I→Operator A) (K:Kraus X Y V A)
    (e:S≃V) (h:ProductReturn P Q τ K):ProductReturn P Q τ (rename K e):=by
  intro i y;refine Eq.trans ?_ (h i y)
  apply Finset.sum_congr rfl;intro x _
  exact e.sum_comp (fun v=>(P i x:ℂ) • (K x y v * τ i * (K x y v).conjTranspose))

def QuantumFaithful {k m n:ℕ} (P:Table (Fin k) (Fin m)) (Q:Table (Fin k) (Fin n)):Prop:=
  ∃d r:ℕ,0<d ∧ ∃(τ:Fin k→Operator (Fin d)) (K:Kraus (Fin m) (Fin n) (Fin r) (Fin d)),
      (∀i,Density (τ i)) ∧ (∀i,(τ i).PosDef) ∧ TNI K ∧ ProductReturn P Q τ K

/-- Exact convertibility of strictly positive raw tables by a faithful helper
is identical in the quantum and classical models. Raw means not necessarily
normalized; the capacity condition is trace nonincrease. -/
theorem raw_faithful_iff {k m n:ℕ} (hk:0<k) (hm:0<m) (hn:0<n)
    (P:Table (Fin k) (Fin m)) (Q:Table (Fin k) (Fin n)) (hp:Positive P) (hq:Positive Q):
    QuantumFaithful P Q ↔ FaithfulReplacement P Q:=by
  constructor
  · rintro ⟨d,r,hd,τ,K,density,faith,cap,ret⟩
    exact faithful_quantum_catalysis k m n d r hk hm hn hd P Q τ K hp hq density faith cap ret
  · rintro ⟨a,ha,R,C,h,hr,_⟩
    let e:Fin (Fintype.card (Fin a×Fin a))≃(Fin a×Fin a):=(Fintype.equivFin _).symm
    refine ⟨a,_,ha,fun i=>diagState (R i),rename (encode C) e,
      encoded_density R h.nonneg h.normalized,fun i=>(faithful_diag_iff _).mpr (hr i),?_,
      rename_return P Q _ (encode C) e (encoded_return P Q R C h.capacity.1 h.exactReturn)⟩
    intro x;rw [rename_effect];exact encoded_tni C h.capacity x

def QuantumWith {k m n:ℕ} (P:Table (Fin k) (Fin m)) (Q:Table (Fin k) (Fin n))
    (nerve:Set (Finset (Fin k))) (order:Fin k→Fin k→Prop):Prop:=
  ∃d r:ℕ,0<d ∧ ∃(τ:Fin k→Operator (Fin d)) (K:Kraus (Fin m) (Fin n) (Fin r) (Fin d)),
    (∀i,Density (τ i)) ∧ TP K ∧ ProductReturn P Q τ K ∧ quantumNerve τ=nerve ∧
      ∀i j,operatorSupport (τ i)≤operatorSupport (τ j) ↔ order i j

def ClassicalWith {k m n:ℕ} (P:Table (Fin k) (Fin m)) (Q:Table (Fin k) (Fin n))
    (nerve:Set (Finset (Fin k))) (order:Fin k→Fin k→Prop):Prop:=
  ∃a:ℕ,0<a ∧ ∃(R:Table (Fin k) (Fin a)) (C:(Fin m×Fin a)→(Fin n×Fin a)→ℝ),
    ClassicalWitness P Q R C ∧ Stochastic C ∧ classicalNerve R=nerve ∧
      ∀i j,(∀l,0<R i l→0<R j l) ↔ order i j

/-- A stronger normalized iff: prescribe the helper's entire intersection nerve
and support-inclusion preorder on the hypothesis labels. Neither full support
nor commuting input density matrices are imposed. -/
theorem normalized_with_support_iff {k m n:ℕ} (hk:0<k) (hm:0<m) (hn:0<n)
    (P:Table (Fin k) (Fin m)) (Q:Table (Fin k) (Fin n)) (hp:Positive P) (hq:Positive Q)
    (np:Normalized P) (nq:Normalized Q) (nerve:Set (Finset (Fin k))) (order:Fin k→Fin k→Prop):
    QuantumWith P Q nerve order ↔ ClassicalWith P Q nerve order:=by
  constructor
  · rintro ⟨d,r,hd,τ,K,density,cap,ret,N,O⟩
    obtain ⟨⟨a,ha,R,C,w,sto,nerv,pre⟩,_⟩:=
      singular_quantum_catalysis k m n d r hk hm hn hd P Q τ K hp hq np nq density cap ret
    exact ⟨a,ha,R,C,w,sto,nerv.trans N,fun i j=>(pre i j).symm.trans (O i j)⟩
  · rintro ⟨a,ha,R,C,w,sto,N,O⟩
    let e:Fin (Fintype.card (Fin a×Fin a))≃(Fin a×Fin a):=(Fintype.equivFin _).symm
    refine ⟨a,_,ha,fun i=>diagState (R i),rename (encode C) e,
      encoded_density R w.nonneg w.normalized,?_,
      rename_return P Q _ (encode C) e (encoded_return P Q R C sto.1 w.exactReturn),
      (diagonal_nerve w.nonneg).symm.trans N,fun i j=>(diagonal_preorder w.nonneg i j).trans (O i j)⟩
    intro x;rw [rename_effect];exact encoded_tp C sto x

#print axioms raw_faithful_iff
#print axioms normalized_with_support_iff
end Release007.Operational