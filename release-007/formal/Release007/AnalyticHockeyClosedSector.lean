import Release007.AnalyticHockeyClosedScale
/-! # Actual sector gaps, without positive-support or active-list restrictions -/
noncomputable section
open Matrix Set
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace Release007.Graded
open Analytic.Hockey Induction.Quadratic
variable {I X Y G:Type*} [Fintype I] [Fintype X] [Fintype Y] [AddCommGroup G] [DecidableEq G]
def closedExterior (p:Table I X) (a:X→G) (H:Flags I G) (g:G) (i:I) (n:ℕ)
    (j:Fin (n+1)→I) (t:ℝ) (u:Fin (n+1)→ℝ):=
  ∑z:Occ a H.grade g,exteriorWeight (fun l=>p l z.1.1) i j t u *
    closedProfile (H.block i z.1.2) n (fun l=>H.block (j l) z.1.2) t u

theorem closedExterior_eq (p:Table I X) (hp:Positive p) (a:X→G) (H:Flags I G) (g:G) (i:I) (n:ℕ)
    (j:Fin (n+1)→I) {t:ℝ} (ht:0<t) (u:Fin (n+1)→ℝ) (hu:∀l,0≤u l) (hs:∑l,u l=1) :
    (∑z:Occ a H.grade g,closedProfile (liftedState p a H g i z) n (fun l=>liftedState p a H g (j l) z) t u)=
    closedExterior p a H g i n j t u:=by
  classical
  apply Finset.sum_congr rfl;intro z _
  letI:Nonempty (Fin (H.dim z.1.2)):=⟨⟨0,H.dim_pos _⟩⟩
  exact closed_scale n (H.faithful i _) (fun l=>H.block (j l) _) (fun l=>H.faithful (j l) _)
    (hp i _) (fun l=>p (j l) z.1.1) (fun l=>hp (j l) _) ht u hu hs

theorem closedExterior_strict (p:Table I X) (q:Table I Y) (hp:Positive p) (hq:Positive q)
    (a:X→G) (b:Y→G) (H:Flags I G) (g:G) (h:quantumSector p q a b H g) (i:I) (n:ℕ)
    (j:Fin (n+1)→I) {t:ℝ} (ht:0<t) (u:Fin (n+1)→ℝ) (hu:∀l,0≤u l) (hs:∑l,u l=1)
    (gap:occMass q b H i g<occMass p a H i g ∨ ∃l,0<u l ∧ sectorKL q b H i (j l) g<sectorKL p a H i (j l) g) :
    closedExterior q b H g i n j t u<closedExterior p a H g i n j t u:=by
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
  apply (closedExterior_eq q hq b H g i n j ht u hu hs).symm.trans_lt
  apply LT.lt.trans_eq _ (closedExterior_eq p hp a H g i n j ht u hu hs)
  apply (closed_dpi H S T K hk n A B C D hA hB hC hD mA mB ht u hu).2
  obtain ⟨l,ul,hl⟩:∃l:Fin (n+1),0<u l ∧ ((∑w,(C w).trace.re)<∑z,(A z).trace.re ∨
      (∑w,rawKL (C w) (D l w))<∑z,rawKL (A z) (B l z)):=by
    rcases gap with mass | ⟨l,ul,kl⟩
    · obtain ⟨l,ul⟩:∃l,0<u l:=by
        by_contra! hn
        linarith [Finset.sum_nonpos (s:=Finset.univ) (f:=u) (fun j _=>hn j)]
      exact ⟨l,ul,Or.inl ((lifted_mass q b H g i).trans_lt (mass.trans_eq (lifted_mass p a H g i).symm))⟩
    · exact ⟨l,ul,Or.inr kl⟩
  exact ⟨l,ul,blocks_strict H S T K hk A (B l) C (D l) hA (hB l) hC (hD l) mA (mB l) ht hl⟩

#print axioms closedExterior_eq
#print axioms closedExterior_strict
end Release007.Graded