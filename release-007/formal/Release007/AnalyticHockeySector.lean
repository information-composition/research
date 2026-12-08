import Release007.AnalyticCentralSector
import Release007.AnalyticHockeySimplex
import Release007.AnalyticHockeyRigidity
/-! # Strict sufficient exterior moment for the actual graded quantum transformation.
This is an integrated-testing (not sandwiched Rényi) exterior alternative. -/
noncomputable section
open Matrix Set
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace Release007.Graded
open Analytic.Hockey Induction.Quadratic
variable {I X Y G:Type*} [Fintype I] [Fintype X] [Fintype Y] [AddCommGroup G] [DecidableEq G]
def exteriorWeight {J:Type*} [Fintype J] (v:I→ℝ) (i:I) (j:J→I) (t:ℝ) (u:J→ℝ) :=
  v i^(1+t)*∏l,v (j l)^(-(t*u l))

def trueExterior (p:Table I X) (a:X→G) (H:Flags I G) (g:G) (i:I) (n:ℕ)
    (j:Fin (n+1)→I) (t:ℝ) (u:Fin (n+1)→ℝ):=
  ∑z:Occ a H.grade g,exteriorWeight (fun l=>p l z.1.1) i j t u *
    profile (H.block i z.1.2) n (fun l=>H.block (j l) z.1.2) t u

theorem trueExterior_eq (p:Table I X) (hp:Positive p) (a:X→G) (H:Flags I G) (g:G) (i:I) (n:ℕ)
    (j:Fin (n+1)→I) {t:ℝ} (ht:0<t) (u:Fin (n+1)→ℝ) (hu:∀l,0<u l) (hs:∑l,u l=1) :
    (∑z:Occ a H.grade g,profile (liftedState p a H g i z) n (fun l=>liftedState p a H g (j l) z) t u)=
    trueExterior p a H g i n j t u:=by
  classical
  have su:(∑l,t*u l)=t:=by rw [←Finset.mul_sum,hs,mul_one]
  apply Finset.sum_congr rfl;intro z _
  letI:Nonempty (Fin (H.dim z.1.2)):=⟨⟨0,H.dim_pos _⟩⟩
  simpa only [su,profile,liftedState,exteriorWeight] using
    profile_scale n (fun l=>t*u l) (fun l=>p (j l) z.1.1) (fun l=>mul_pos ht (hu l))
      (fun l=>hp _ _) (fun l=>H.block (j l) z.1.2) (H.faithful i z.1.2) (hp i z.1.1)

theorem lifted_mass (p:Table I X) (a:X→G) (H:Flags I G) (g:G) (i:I) :
    (∑z:Occ a H.grade g,(liftedState p a H g i z).trace.re)=occMass p a H i g:=by
  simp only [occMass,liftedState,traceTable,Matrix.trace_smul,Complex.smul_re,smul_eq_mul]

theorem trueExterior_strict (p:Table I X) (q:Table I Y) (hp:Positive p) (hq:Positive q)
    (a:X→G) (b:Y→G) (H:Flags I G) (g:G) (h:quantumSector p q a b H g) (i:I) (n:ℕ)
    (j:Fin (n+1)→I) {t:ℝ} (ht:0<t) (u:Fin (n+1)→ℝ) (hu:∀l,0<u l) (hs:∑l,u l=1)
    (gap:occMass q b H i g<occMass p a H i g ∨ ∃l,sectorKL q b H i (j l) g<sectorKL p a H i (j l) g) :
    trueExterior q b H g i n j t u<trueExterior p a H g i n j t u:=by
  classical
  obtain ⟨r,K,hk,he⟩:=h
  let S:=fun z:Occ a H.grade g=>z.1.2
  let T:=fun w:Occ b H.grade g=>w.1.2
  let A:=liftedState p a H g i
  let B:=fun l=>liftedState p a H g (j l)
  let C:=liftedState q b H g i
  let D:=fun l=>liftedState q b H g (j l)
  have hA z:(A z).PosDef:=(H.faithful i _).smul (hp i _)
  have hB l z:(B l z).PosDef:=(H.faithful (j l) _).smul (hp (j l) _)
  have hC w:(C w).PosDef:=(H.faithful i _).smul (hq i _)
  have hD l w:(D l w).PosDef:=(H.faithful (j l) _).smul (hq (j l) _)
  have mA:=lifted_maps p a q b H g K he i
  have mB l:=lifted_maps p a q b H g K he (j l)
  apply (trueExterior_eq q hq b H g i n j ht u hu hs).symm.trans_lt
  apply LT.lt.trans_eq _ (trueExterior_eq p hp a H g i n j ht u hu hs)
  apply (dirichlet_dpi H S T K hk n A B C D hA hB hC hD mA mB ht u hu).2
  obtain ⟨l,hl⟩:∃l:Fin (n+1),(∑w,(C w).trace.re)<∑z,(A z).trace.re ∨
      (∑w,rawKL (C w) (D l w))<∑z,rawKL (A z) (B l z):=by
    rcases gap with mass | ⟨l,kl⟩
    · exact ⟨0,Or.inl ((lifted_mass q b H g i).trans_lt (mass.trans_eq (lifted_mass p a H g i).symm))⟩
    · exact ⟨l,Or.inr kl⟩
  exact ⟨l,blocks_strict H S T K hk A (B l) C (D l) hA (hB l) hC (hD l) mA (mB l) ht hl⟩

#print axioms trueExterior_eq
#print axioms trueExterior_strict
end Release007.Graded