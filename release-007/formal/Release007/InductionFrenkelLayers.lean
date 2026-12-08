import Release007.InductionFrenkelShift
import Release007.AnalyticMatrixTails
import Mathlib.Tactic.Module
/-! Positive inertia of either shifted pencil can be read in *two* ways:
from the physical Hermitian test spectrum or from the relative metric
spectrum. No simultaneous diagonalization or simple eigenvalues required. -/
noncomputable section
namespace Release007.Induction.Frenkel
open Matrix Unitary Relative Analytic.QuantumHinge
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 900000
variable {D:Type*} [Fintype D] [DecidableEq D] {A B:Operator D}

def specFrame {A:Operator D} (a:Spec A):Frame A where
  val:=a.val
  U:=⟨a.U,Unitary.mem_iff.mpr ⟨a.leftU,a.rightU⟩⟩
  dec:=a.dec

theorem diag_aff (v:D→ℝ) (s t:ℝ):diagonalPencil (fun i=>s*v i+t)=s • diagonalPencil v+t • (1:Operator D):=by
  ext i j;by_cases h:i=j
  · subst j;simp [diagonalPencil,Complex.real_smul]
  · simp [diagonalPencil,h]

def affFrame {A:Operator D} (a:Frame A) (s t:ℝ):Frame (s • A+t • 1) where
  val:=fun i=>s*a.val i+t
  U:=a.U
  dec:=by
    rw [diag_aff,map_add]
    conv_lhs => enter [1,2];rw [a.dec]
    simp only [conjStarAlgAut_apply,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one]
    simp

theorem shift_real (A:Operator D) (r:ℝ):shifted A r=A+r • (1:Operator D):=by
  ext i j;simp [shifted,Complex.real_smul]

def pencilLayer (A B:Operator D) (t r:ℝ):Operator D:=shifted A r-t • shifted B r

theorem layer_aff (A B:Operator D) (t r:ℝ):pencilLayer A B t r=(1:ℝ) • (A-t • B)+(-((t-1)*r)) • (1:Operator D):=by
  simp only [pencilLayer,shift_real,smul_add,smul_smul,one_smul];module

theorem lhs_fwd (A:Operator D) (b:Spec B) {r:ℝ} (hr:0≤r) (t:ℝ):
    invRoot b r*pencilLayer A B t r*invRoot b r=(1:ℝ) • delta A b r+(-t) • 1:=by
  unfold pencilLayer;rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,inv_shift b hr];simp only [delta,one_smul,neg_smul,sub_eq_add_neg]

theorem lhs_rev (A:Operator D) (b:Spec B) {r:ℝ} (hr:0≤r) (t:ℝ):
    invRoot b r*pencilLayer B A t r*invRoot b r=(-t) • delta A b r+(1:ℝ) • (1:Operator D):=by
  unfold pencilLayer;rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,inv_shift b hr];simp only [delta,one_smul,neg_smul,sub_eq_add_neg,add_comm]

theorem undo_congr (b:Spec B) {r:ℝ} (hr:0≤r) (T:Operator D):root b r*(invRoot b r*T*invRoot b r)*root b r=T:=by
  simp only [Matrix.mul_assoc,←Matrix.mul_assoc (root b r) (invRoot b r) _,root_inv b hr,inv_root b hr,Matrix.one_mul,Matrix.mul_one]

def layerFrame (hA:A.IsHermitian) (hB:B.IsHermitian) (t r:ℝ):Frame (pencilLayer A B t r) where
  val:=fun i=>1*(pencil_hermitian hA hB t).eigenvalues i+(-((t-1)*r))
  U:=(pencil_hermitian hA hB t).eigenvectorUnitary
  dec:=(layer_aff A B t r).trans (affFrame (Frenkel.canonical (pencil_hermitian hA hB t)) 1 (-((t-1)*r))).dec

theorem layer_val (hA:A.IsHermitian) (hB:B.IsHermitian) (t r:ℝ) (i:D):
    (layerFrame hA hB t r).val i=(pencil_hermitian hA hB t).eigenvalues i-(t-1)*r:=by
  simp [layerFrame,sub_eq_add_neg]

theorem fwd_count (a:Spec A) (b:Spec B) (ha:A.IsHermitian) (hb:B.IsHermitian) {r:ℝ} (hr:0≤r)
    (d:Spec (delta A b r)) (t:ℝ):count (layerFrame ha hb t r).val =
      count (fun i=>1*d.val i+(-t)) := by
  have h:=lhs_fwd A b hr t
  exact inertia (layerFrame ha hb t r) (affFrame (specFrame d) 1 (-t)) (root b r) (invRoot b r)
    (by rw [←h,(show (root b r)ᴴ=root b r from (functional_sa b _).eq)];exact (undo_congr b hr _).symm)
    (by rw [(show (invRoot b r)ᴴ=invRoot b r from (functional_sa b _).eq)];exact h.symm)

theorem rev_count (a:Spec A) (b:Spec B) (ha:A.IsHermitian) (hb:B.IsHermitian) {r:ℝ} (hr:0≤r)
    (d:Spec (delta A b r)) (t:ℝ):count (layerFrame hb ha t r).val =
      count (fun i=>(-t)*d.val i+1) := by
  have h:=lhs_rev A b hr t
  exact inertia (layerFrame hb ha t r) (affFrame (specFrame d) (-t) 1) (root b r) (invRoot b r)
    (by rw [←h,(show (root b r)ᴴ=root b r from (functional_sa b _).eq)];exact (undo_congr b hr _).symm)
    (by rw [(show (invRoot b r)ᴴ=invRoot b r from (functional_sa b _).eq)];exact h.symm)

theorem count_cast (v:D→ℝ):(count v:ℝ)=∑i,if 0<v i then (1:ℝ) else 0:=by
  classical
  rw [count,Fintype.card_subtype,Finset.card_eq_sum_ones]
  simp only [Nat.cast_sum,Finset.sum_filter];apply Finset.sum_congr rfl;intro i _;split_ifs <;> norm_num

def level (p:D→ℝ) (t r:ℝ):ℝ:=∑i,if (t-1)*r<p i then 1 else 0
def angles (v:D→ℝ) (t:ℝ):ℝ:=∑i,if t<v i then 1 else 0

theorem fwd_read (a:Spec A) (b:Spec B) (ha:A.IsHermitian) (hb:B.IsHermitian) {r:ℝ} (hr:0≤r)
    (d:Spec (delta A b r)) (t:ℝ):
    level (pencil_hermitian ha hb t).eigenvalues t r=angles d.val t:=by
  have h:=congrArg (fun k:ℕ=>(k:ℝ)) (fwd_count a b ha hb hr d t)
  simpa only [count_cast,level,angles,layer_val,sub_pos,one_mul,←sub_eq_add_neg] using h

theorem rev_read (a:Spec A) (b:Spec B) (ha:A.IsHermitian) (hb:B.IsHermitian) {r:ℝ} (hr:0≤r)
    (d:Spec (delta A b r)) (t:ℝ):
    level (pencil_hermitian hb ha t).eigenvalues t r=angles (fun i=>(d.val i)⁻¹) t:=by
  have h:=congrArg (fun k:ℕ=>(k:ℝ)) (rev_count a b ha hb hr d t)
  have hl(i:D):0<(-t)*d.val i+1↔t<(d.val i)⁻¹:=by
    rw [←one_div,lt_div_iff₀ (d.pos i),neg_mul];constructor <;> intro h <;> linarith
  simpa only [count_cast,level,angles,layer_val,sub_pos,hl] using h

end Release007.Induction.Frenkel
#print axioms Release007.Induction.Frenkel.fwd_read
#print axioms Release007.Induction.Frenkel.rev_read