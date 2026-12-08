import Release007.HarmonicRawTelescope
/-! Finite type-class estimates sufficient for a genuine common stochastic map.
X,Y can be the alphabets of count vectors at a particular sample length. -/
noncomputable section
open scoped BigOperators
namespace Release007.StrictRaw.FFHT
variable {I X Y:Type} [Fintype I] [Fintype X] [Fintype Y] [DecidableEq I] [DecidableEq Y]
def tolerance (I Y:Type) [Fintype I] [Fintype Y]:ℝ:=
  1/(128*(1+(Fintype.card I:ℝ))*(1+(Fintype.card Y:ℝ)))
def classMass (p:Table I X) (s:X→Option I) (i k:I):ℝ:=∑x,if s x=some k then p i x else 0
def maskMass (q:Table I Y) (U:I→Finset Y) (i:I):ℝ:=∑y∈U i,q i y
def outsideLoad (p:Table I X) (s:X→Option I) (B:X→Y→ℝ) (i:I) (y:Y):ℝ:=
  ∑x,if s x=none then p i x*B x y else 0

/-- Pointwise-in-n, nonasymptotic interface between the large-deviation and exact-filling arguments.
No witness for a stochastic map from p to q is requested. The fallback only maps atypical
source mass to a tiny subdistribution; the reserved supplying type need not be distinct
for different pairs (k,y). Target masks need not be disjoint. -/
structure TypeReserve (p:Table I X) (q:Table I Y) where
  cls:X→Option I
  target:I→Finset Y
  fallback:X→Y→ℝ
  stochastic:Stochastic fallback
  source_typ:∀i,(1/2:ℝ)<classMass p cls i i
  target_typ:∀i,(1/2:ℝ)<maskMass q target i
  cross:∀i k,i≠k→∀y∈target k,classMass p cls i k*q k y≤tolerance I Y*q i y
  shed:∀i y,outsideLoad p cls fallback i y≤tolerance I Y*q i y
  supply:∀k y,y∉target k→∃x,q k y≤tolerance I Y*p k x ∧
    ∀i,i≠k→q k y*p i x≤tolerance I Y*q i y*p k x

theorem tolerance_pos (I Y:Type) [Fintype I] [Fintype Y]:0<tolerance I Y:=by unfold tolerance;positivity
theorem tolerance_card (I Y:Type) [Fintype I] [Fintype Y]:
    (1+(Fintype.card I:ℝ))*(1+(Fintype.card Y:ℝ))*tolerance I Y=1/128:=by
  have A:0<1+(Fintype.card I:ℝ):=by positivity
  have B:0<1+(Fintype.card Y:ℝ):=by positivity
  unfold tolerance;field_simp

end Release007.StrictRaw.FFHT