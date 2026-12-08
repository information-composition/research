import Release007.InductionHeadline
import Release007.InductionEmbedding
/-! Standalone unconditional form of the stronger selected-grade theorem (manuscript
Theorem 3). The helper's grade masses obey exact convolution; the selected raw maps
are genuine finite substochastic kernels. -/
noncomputable section
namespace Release007.Graded
open StrictRaw Module

theorem selected_catalysis_lattice : ∀n,0<n→SelectedGradeStatement n:=by
  apply selected_of_strict
  intro n hn
  cases n with
  | zero=>omega
  | succ k=>
    intro X Y G fx fy ag dg
    exact @strict_of_residual_gate (Fin (k+1)) _ _ _
      (normalized_of_large_sample (FFHT.finite_large_sample (Fin (k+1))))
      (residual_of_scalar (scalar_of_bounded (physical_bounded_window k))) X Y G fx fy ag dg

theorem selected_quantum_catalysis {I X Y G:Type} [Fintype I] [Nonempty I] [Fintype X] [Nonempty X]
    [Fintype Y] [Nonempty Y] [AddCommGroup G] [DecidableEq G] [IsTorsionFree ℤ G]
    (P:Table I X) (Q:Table I Y) (a:X→G) (b:Y→G) (H:Flags I G) (U:Set G)
    (hp:Positive P) (hq:Positive Q) (hc:∀t∈U,quantumSector P Q a b H t):
    SelectedReplacement P Q a b H U:=
  selected_torsionfree (selected_catalysis_lattice _ Fintype.card_pos) P Q a b H U hp hq hc

end Release007.Graded
#print axioms Release007.Graded.selected_catalysis_lattice
#print axioms Release007.Graded.selected_quantum_catalysis