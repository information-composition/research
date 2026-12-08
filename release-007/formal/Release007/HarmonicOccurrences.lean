import Release007.HarmonicSelectiveCut
import Release007.HarmonicGradeRestriction
import Release007.HarmonicConservedGrades
/-! # One finite suffix per physical occurrence; recursion may remove different prefixes of the same flag -/
noncomputable section
open Matrix
open scoped Matrix ComplexOrder BigOperators
namespace Release007.Harmonic
variable {J I G:Type} [Fintype J] [DecidableEq J] {d:ℕ} {u:J→ℝ} {row:Option J→I} {ap:I}

/-- The denominator/numerator equalities are stored separately so that a
frozen occurrence literally retains its old precomputed forest. -/
structure OccMemory (row:Option J→I) (ap:I) (d:ℕ) (u:J→ℝ) where
  dim:ℕ
  block:I→Operator (Fin dim)
  pd:∀i,(block i).PosDef
  den:Option J→Operator (Fin dim)
  numer:Operator (Fin dim)
  denom:∀j,den j=block (row j)
  apex:numer=block ap
  forest:PrefixForest d u dim den numer

def PrefixChoice.memory {H:Graded.Flags I G} (S:PrefixChoice H row ap d u) (c:Fin H.count) : OccMemory row ap d u where
  dim:=H.dim c
  block:=fun i=>H.block i c
  pd:=fun i=>H.faithful i c
  den:=fun j=>H.block (row j) c
  numer:=H.block ap c
  denom:=fun _=>rfl
  apex:=rfl
  forest:=.active (H.dim_pos c) (S.tree c)

def OccMemory.residue (B:OccMemory row ap d u) {t} (C:ForestClip B.forest t) : OccMemory row ap d u where
  dim:=C.m
  block:=fun i=>C.tailᴴ*B.block i*C.tail
  pd:=fun i=>(B.pd i).conjTranspose_mul_mul_same (Release007.Induction.isoFrame_injective C.tailIso)
  den:=C.den
  numer:=C.numer
  denom j:=by rw [C.den_eq,B.denom]
  apex:=C.numer_eq.trans (congrArg (fun W=>C.tailᴴ*W*C.tail) B.apex)
  forest:=C.rest

theorem PrefixForest.some_of_dim {n A H} (f:PrefixForest d u n A H) (hn:0<n) :
    ∃m,f.score=some m := by
  cases f with
  | empty => omega
  | active h t=>exact ⟨_,rfl⟩

def OccMemory.top (B:OccMemory row ap d u) (hn:0<B.dim) : ℝ := (B.forest.some_of_dim hn).choose

theorem OccMemory.score_top (B:OccMemory row ap d u) (hn:0<B.dim) :
    B.forest.score=some (B.top hn) := (B.forest.some_of_dim hn).choose_spec

theorem OccMemory.top_property (B:OccMemory row ap d u) (hn:0<B.dim) :
    TopHeight (normalizedMean d u B.den) B.numer (B.top hn) := (B.forest.score_active (B.score_top hn)).2

def gradeFactor {X:Type} (p:Table I X) (row:Option J→I) (ap:I) (u:J→ℝ) (x:X) :=
  p ap x/scaleWeight u (fun j=>p (row j) x)

theorem gradeFactor_pos {X:Type} (p:Table I X) (hp:Positive p) (row:Option J→I) (ap:I) (u:J→ℝ) (x:X) :
    0<gradeFactor p row ap u x :=
  div_pos (hp _ _) (scaleWeight_pos u _ (fun j=>hp _ _))

abbrev intrinsic {X:Type} (p:Table I X) (row:Option J→I) (ap:I) (u:J→ℝ) (x:X) (h:ℝ) :=
  h/gradeFactor p row ap u x

abbrev levelCell {X:Type} (S:X→OccMemory row ap d u) (p:Table I X) (x:X) (t:ℝ) :=
  (S x).forest.atLevel (intrinsic p row ap u x t)

def anchorAtom {X:Type} [Fintype X] (S:X→OccMemory row ap d u) (p:Table I X) (h:ℝ) :=
  ∑x,p (row none) x*((levelCell S p x h).amount ((S x).block (row none))).re

abbrev anchorDelta {X Y:Type} [Fintype X] [Fintype Y] (S:X→OccMemory row ap d u) (T:Y→OccMemory row ap d u)
    (p:Table I X) (q:Table I Y) (h:ℝ) := anchorAtom S p h-anchorAtom T q h

/-- Any fixed non-peeled height has the very same signed anchor coefficient
on the resulting residual, even though its underlying cells have been
reexpressed in smaller Hilbert spaces. -/
theorem residue_atom {X:Type} [Fintype X] (S:X→OccMemory row ap d u) (p:Table I X) (hp:Positive p)
    (h v:ℝ) (C:∀x,ForestClip (S x).forest (intrinsic p row ap u x h)) (hv:v≠h) :
    anchorAtom (fun x=>(S x).residue (C x)) p v=anchorAtom S p v := by
  apply Finset.sum_congr rfl
  intro x _
  have hn:intrinsic p row ap u x v≠intrinsic p row ap u x h:=fun he=>
    hv ((div_left_inj' (gradeFactor_pos p hp row ap u x).ne').mp he)
  have e:=(C x).mass_other _ hn ((S x).block (row none))
  exact congrArg (fun a:ℂ=>p (row none) x*a.re) e.symm

end Release007.Harmonic

