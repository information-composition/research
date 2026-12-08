import Release007.HarmonicDiagnostic
/-! # Individual active likelihood coordinates (28) and the physical identity used to restore omitted rows -/
noncomputable section
open Matrix
open scoped Matrix ComplexOrder BigOperators
namespace Release007.Harmonic
variable {I J G X:Type} [Fintype J]
abbrev ActiveIndex (J:Type):=Option (Option J)
abbrev activeAnchor (J:Type):ActiveIndex J:=some none
def activeRows (p:Table I X) (row:Option J→I) (ap:I) : Table (ActiveIndex J) X
  | none=>p ap
  | some j=>p (row j)

def activeVector (u:J→ℝ) (m:ℝ×(J→ℝ)) : ActiveIndex J→ℝ
  | none=>m.1+∑j,u j*m.2 j
  | some none=>0
  | some (some j)=>m.2 j

theorem activeVector_add (u:J→ℝ) (m n:ℝ×(J→ℝ)) : activeVector u (m+n)=activeVector u m+activeVector u n := by
  funext i
  rcases i with _|(_|j)
  · simp only [activeVector,Pi.add_apply,Prod.fst_add,Prod.snd_add,mul_add,Finset.sum_add_distrib];ring
  · simp [activeVector]
  · rfl

theorem activeVector_injective (u:J→ℝ) : Function.Injective (activeVector u) := by
  intro m n e
  have h₂:m.2=n.2:=funext (fun j=>congrFun e (some (some j)))
  have h:=congrFun e none
  change m.1+(∑j,u j*m.2 j)=n.1+(∑j,u j*n.2 j) at h
  rw [h₂] at h
  exact Prod.ext (add_right_cancel h) h₂

theorem activeVector_surjects_anchor_zero (u:J→ℝ) (L:ActiveIndex J→ℝ) (h:L (activeAnchor J)=0) :
    ∃z,activeVector u z=L := by
  let c:=fun j=>L (some (some j))
  refine ⟨(L none-∑j,u j*c j,c),?_⟩
  funext i; rcases i with _|(_|j)
  · change L none-(∑j,u j*c j)+(∑j,u j*c j)=L none;ring
  · exact h.symm
  · rfl

def activeChar (u:J→ℝ) (i:ActiveIndex J) : (G×ℝ)×(J→ℝ) → ℝ := fun z=>activeVector u (z.1.2,z.2) i

def activeHom [AddCommGroup G] (u:J→ℝ) (i:ActiveIndex J) : ((G×ℝ)×(J→ℝ)) →+ ℝ where
  toFun:=activeChar u i
  map_zero':=by rcases i with _|(_|j)<;>simp [activeChar,activeVector]
  map_add' x y:=congrFun (activeVector_add u (x.1.2,x.2) (y.1.2,y.2)) i

theorem physical_apex_log [DecidableEq J] (p:Table I X) (hp:Positive p) (row:Option J→I) (ap:I) (u:J→ℝ) (x:X) :
    Real.log (gradeFactor p row ap u x)+(∑j,u j*Real.log (p (row (some j)) x/p (row none) x))=
      Real.log (p ap x/p (row none) x) := by
  let pp:=fun j=>p (row j) x
  have hw:=scaleWeight_eq u pp (fun j=>hp _ _)
  have hneg (j):u j*logShift pp j= -(u j*Real.log (p (row (some j)) x/p (row none) x)):=by
    simp only [logShift,pp,Real.log_div (hp _ _).ne' (hp _ _).ne'];ring
  change Real.log (p ap x/scaleWeight u pp)+_=_
  have hh:0<pp none:=hp _ _
  rw [Real.log_div (hp ap x).ne' (scaleWeight_pos u pp (fun j=>hp _ _)).ne',hw,logWeight,
    Real.log_div hh.ne' (Real.exp_pos _).ne',Real.log_exp,
    Real.log_div (hp ap x).ne' (hp (row none) x).ne']
  simp_rw [hneg]
  rw [Finset.sum_neg_distrib]
  change Real.log _-(Real.log _ - -_)+_=_
  ring

theorem physical_active_vector [DecidableEq J] [AddCommGroup G] (a:X→G) (p:Table I X) (hp:Positive p)
    (row:Option J→I) (ap:I) (u:J→ℝ) (x:X) :
    Induction.logLik (activeRows p row ap) (activeAnchor J) x=
      activeVector u (((augmentedPhysical a p row ap u x).1.2),(augmentedPhysical a p row ap u x).2) := by
  funext i;rcases i with _|(_|j)
  · exact (physical_apex_log p hp row ap u x).symm
  · change Real.log (p (row none) x/p (row none) x)=0
    rw [div_self (hp _ _).ne',Real.log_one]
  · rfl

variable [DecidableEq J] [AddCommGroup G] [DecidableEq G] {d:ℕ} {u:J→ℝ} {row:Option J→I} {ap:I} {H:Graded.Flags I G}

def PrefixChoice.diagRows (S:PrefixChoice H row ap d u) : Table (ActiveIndex J) (Fin S.augFlags.count) :=
  fun i f=>Real.exp (activeChar u i (S.augFlags.grade f))*(S.augFlags.block (row none) f).trace.re

theorem PrefixChoice.diagRows_pos (S:PrefixChoice H row ap d u) : Positive S.diagRows :=
  fun i f=>mul_pos (Real.exp_pos _) (Graded.traceTable_pos S.augFlags _ f)

theorem PrefixChoice.diag_anchor (S:PrefixChoice H row ap d u) (f) :
    S.diagRows (activeAnchor J) f=(S.augFlags.block (row none) f).trace.re := by
  simp [PrefixChoice.diagRows,activeChar,activeVector,activeAnchor]

theorem PrefixChoice.diag_vector (S:PrefixChoice H row ap d u) (f) :
    Induction.logLik S.diagRows (activeAnchor J) f=
    activeVector u ((S.augFlags.grade f).1.2,(S.augFlags.grade f).2) := by
  funext i
  change Real.log (S.diagRows i f / S.diagRows (activeAnchor J) f)=_
  rw [S.diag_anchor]
  change Real.log (Real.exp _ * _ / _)=_
  have hh:0<(S.augFlags.block (row none) f).trace.re:=Graded.traceTable_pos S.augFlags _ _
  rw [mul_div_cancel_right₀ _ hh.ne',Real.log_exp];rfl

end Release007.Harmonic
