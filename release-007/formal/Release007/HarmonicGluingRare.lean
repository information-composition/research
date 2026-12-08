import Release007.HarmonicGluingBulk
import Release007.HarmonicGluingMass
/-! # The concrete finite physical bulk/rare pool in §4.3
Indices of a rare slice are (atlas center, one unchanged ordinary spectator label).
This is the *same table* on all sectors and across all directions. -/
noncomputable section
open scoped BigOperators
namespace Release007.Graded.RawFlagTable
open StrictRaw
variable {I C M F X Y G:Type} [Fintype I] [DecidableEq I] [Fintype C] [Fintype M] [DecidableEq M]
    [Fintype F] [DecidableEq F] [Fintype X] [Fintype Y] [AddCommGroup G] [DecidableEq G]
def rareComponent (B:RawFlagTable I C) (R:M→RawFlagTable I C) : Option (M×F)→RawFlagTable I C
  | none=>B
  | some z=>R z.1
def rareWeight (v:Table I M) (F₀:Table I F):Table I (Option (M×F))
  | _,none=>1
  | i,some z=>v i z.1*F₀ i z.2
theorem rareWeight_pos {v:Table I M} {F₀:Table I F} (hv:Positive v) (hf:Positive F₀):Positive (rareWeight v F₀):=by
  rintro i (_|z);exact zero_lt_one;exact mul_pos (hv i _) (hf i _)

def bulkRare (B:RawFlagTable I C) (R:M→RawFlagTable I C) (v:Table I M) (F₀:Table I F)
    (hv:Positive v) (hf:Positive F₀):RawFlagTable I C:=
  mix (rareComponent B R) (rareWeight v F₀) (rareWeight_pos hv hf)

theorem bulkRare_mass (B:RawFlagTable I C) (R:M→RawFlagTable I C) (v:Table I M) (F₀:Table I F)
    (hv:Positive v) (hf:Positive F₀) (nf:Normalized F₀) (c:C) (i:I):
    mass ((bulkRare B R v F₀ hv hf).row c) i=mass (B.row c) i+∑m,v i m*mass ((R m).row c) i:=by
  rw [show mass ((bulkRare B R v F₀ hv hf).row c) i=_ from mix_mass ..]
  rw [Fintype.sum_option,Fintype.sum_prod_type]
  simp only [rareWeight,rareComponent,one_mul,mass]
  congr 1;apply Finset.sum_congr rfl;intro m _
  simp only [mul_assoc,←Finset.mul_sum,←Finset.sum_mul,nf i,mul_one,one_mul]

theorem bulkRare_exact (B:RawFlagTable I C) (R:M→RawFlagTable I C) (v:Table I M) (F₀:Table I F)
    (hv:Positive v) (hf:Positive F₀) (nf:Normalized F₀) (h:Table I C)
    (budget:∀c i,mass (B.row c) i=h i c-∑m,v i m*mass ((R m).row c) i):
    ∀c i,mass ((bulkRare B R v F₀ hv hf).row c) i=h i c:=by
  intro c i;rw [bulkRare_mass B R v F₀ hv hf nf,budget];ring

variable (B:RawFlagTable I C) (R:M→RawFlagTable I C) (v:Table I M) (F₀:Table I F) (hv:Positive v) (hf:Positive F₀)
variable (d:C→G) (p:Table I X) (q:Table I Y) (a:X→G) (b:Y→G) (t:G)
variable (D:(m:M)→Peel ((R m).sector p a d t) ((R m).sector q b d t))
def rareParts (s:Option (M×F)):
    Peel ((rareComponent B R s).sector p a d t) ((rareComponent B R s).sector q b d t) :=
  match s with
  | none=>Peel.leaveAll _ _
  | some z=>D z.1
def bulkRarePeel:Peel ((bulkRare B R v F₀ hv hf).sector p a d t) ((bulkRare B R v F₀ hv hf).sector q b d t):=
  mixPeel _ _ (rareWeight_pos hv hf) d p q a b t (rareParts B R d p q a b t D)

theorem bulkRare_residual_exact_mass (hD:∀m,(D m).Conserves) (i:I):
    mass (bulkRarePeel B R v F₀ hv hf d p q a b t D).leftoverSource i-
    mass (bulkRarePeel B R v F₀ hv hf d p q a b t D).leftoverTarget i=
    mass ((bulkRare B R v F₀ hv hf).sector p a d t) i - mass ((bulkRare B R v F₀ hv hf).sector q b d t) i:=by
  apply mixed_residual_exact_gap (rareComponent B R) (rareWeight v F₀) (rareWeight_pos hv hf) d p q a b t (rareParts B R d p q a b t D) _ i
  rintro (_|z)
  · exact Peel.leaveAll_conserves (B.sector p a d t) (B.sector q b d t)
  · exact hD z.1

theorem rare_coeff_none (α:I→ℝ):Real.exp (score α (rareWeight v F₀) none)=1:=by simp [score,rareWeight]
include hv hf in
theorem rare_coeff_some (α:I→ℝ) (m:M) (f:F):Real.exp (score α (rareWeight v F₀) (some (m,f)))=
    Real.exp (score α v m)*Real.exp (score α F₀ f):=by
  simp only [score,rareWeight,Real.log_mul (hv _ _).ne' (hf _ _).ne',mul_add,Finset.sum_add_distrib,Real.exp_add]

end Release007.Graded.RawFlagTable
#print axioms Release007.Graded.RawFlagTable.bulkRare_exact

