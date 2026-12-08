import Release007.InductionPhysicalPair

/-! §7.3 Eq.(41) end to end: all actual Cartesian augmented grade sectors,
every retained/spectator row, all old grade traces and support, exact
omitted/anchor coefficient. No condition imposed outside the neutral set. -/
noncomputable section
namespace Release007.Graded
open Matrix Induction Induction.Neutral Induction.Quadratic
open scoped BigOperators MatrixOrder ComplexOrder
set_option maxHeartbeats 1000000
variable {I X Y G:Type*} [Fintype X] [Fintype Y] [AddCommGroup G] [DecidableEq G]

def pairOccEquiv {C F:Type*} {D:C→Type*} (a:X→G) (l:X→ℝ) (g:C→G) (d:(c:C)→D c→ℝ)
    (e:F≃Σc,D c) (t:G) (q:ℝ) :
    Occ (fun x=>(a x,l x)) (fun f=>(g (e f).1,d _ (e f).2)) (t,q) ≃
    {u:Σz:Occ a g t,D z.1.2 // l u.1.1.1+d _ u.2=q} where
  toFun z:=⟨⟨⟨(z.1.1,(e z.1.2).1),congrArg Prod.fst z.2⟩,(e z.1.2).2⟩,congrArg Prod.snd z.2⟩
  invFun u:=⟨(u.1.1.1.1,e.symm ⟨u.1.1.1.2,u.1.2⟩),by
    apply Prod.ext
    · change a _+g (e (e.symm _)).1=t
      rw [e.apply_symm_apply]; exact u.1.1.2
    · change l _+d _ (e (e.symm _)).2=q
      rw [e.apply_symm_apply]; exact u.2⟩
  left_inv z:=by apply Subtype.ext; simp
  right_inv u:=by
    rcases u with ⟨⟨⟨⟨x,c⟩,h⟩,f⟩,hf⟩
    apply Subtype.ext
    simp
    exact (Sigma.ext_iff.mp (e.apply_symm_apply (⟨c,f⟩:Σc,D c))).2

namespace NeutralEvidence
variable {P:Table I X} {Q:Table I Y} {a:X→G} {b:Y→G} {H:Flags I G} {i j:I} {U:Set G}
variable (E:NeutralEvidence P Q a b H i j U)

def inEquiv (t:{g:G//g∈U}) (s:ℝ) : Occ (pairAug a P i j) E.refined.grade (t.1,s) ≃ E.layout.InAt t s :=
  pairOccEquiv a (logRatio (P i) (P j)) H.grade (fun _ l=>E.layout.charge l) E.index.symm t.1 s
def outEquiv (t:{g:G//g∈U}) (s:ℝ) : Occ (pairAug b Q i j) E.refined.grade (t.1,s) ≃ E.layout.OutAt t s :=
  pairOccEquiv b (logRatio (Q i) (Q j)) H.grade (fun _ l=>E.layout.charge l) E.index.symm t.1 s

theorem refined_quantum (t:{g:G//g∈U}) (s:ℝ) :
    quantumSector P Q (pairAug a P i j) (pairAug b Q i j) E.refined (t.1,s) := by
  classical
  let S:=E.inEquiv t s
  let T:=E.outEquiv t s
  let K:HKraus E.refined (fun z:Occ (pairAug a P i j) E.refined.grade (t.1,s)=>z.1.2)
    (fun w:Occ (pairAug b Q i j) E.refined.grade (t.1,s)=>w.1.2) (E.bound t) :=
      fun z w k=>E.layout.fiberK t s (S z) (T w) k
  refine ⟨E.bound t,K,?_,?_⟩
  · intro z
    have htp:=E.layout.fiber_tp t s (S z)
    let f:=fun w:E.layout.OutAt t s=>∑k,(E.layout.fiberK t s (S z) w k)ᴴ*E.layout.fiberK t s (S z) w k
    have he : hEffect E.refined _ _ K z=1 := (T.sum_comp f).trans htp
    rw [he,sub_self]; exact PosSemidef.zero
  · intro h w
    let X:(z:E.diagram.Z t)→Operator (Fin (H.dim (E.diagram.src t z))):=scaled (fun z:Occ a H.grade t.1=>z.1.2) (H.block h) (fun z=>P h z.1.1)
    let Y:(w:E.diagram.W t)→Operator (Fin (H.dim (E.diagram.dst t w))):=scaled (fun z:Occ b H.grade t.1=>z.1.2) (H.block h) (fun z=>Q h z.1.1)
    have hm:=E.layout.fiber_maps t s X Y (fun v=>E.raw_maps t h v) (T w)
    let f:=fun z:E.layout.InAt t s=>∑k,E.layout.fiberK t s z (T w) k*
      ((E.layout.U z.1.2)ᴴ*X z.1.1*E.layout.U z.1.2)*(E.layout.fiberK t s z (T w) k)ᴴ
    have re : (∑z,f (S z))=(E.layout.U (T w).1.2)ᴴ*Y (T w).1.1*E.layout.U (T w).1.2 := (S.sum_comp f).trans hm
    simpa only [f,X,Y,scaled,Matrix.smul_mul,Matrix.mul_smul] using re

theorem projected_masses (h:I) (t:G) :
    flagMass (fun n=>(E.refined.grade n).1) (traceTable E.refined) h t=flagMass H.grade (traceTable H) h t := by
  classical
  let f:=fun x:E.All=>if H.grade x.1=t then ((E.layout.U x.2)ᴴ*H.block h x.1*E.layout.U x.2).trace.re else 0
  calc _=∑n,f (E.index.symm n) := by
          unfold flagMass fiberMass
          apply Finset.sum_congr rfl
          intro n _
          by_cases hq:H.grade (E.index.symm n).1=t
          · have hh:(E.refined.grade n).1=t:=hq
            simp only [if_pos hh,f,if_pos hq]
            rfl
          · have hh:(E.refined.grade n).1≠t:=hq
            simp only [if_neg hh,f,if_neg hq]
       _=∑x:E.All,f x := E.index.symm.sum_comp f
       _=_ := by
         rw [Fintype.sum_sigma]
         unfold flagMass fiberMass
         apply Finset.sum_congr rfl
         intro c _
         by_cases he:H.grade c=t
         · simpa only [f,he,if_pos rfl,traceTable] using E.layout.traces (H.block h) c
         · simp [he,f]

theorem projected_support :
    flagSupport (fun n=>(E.refined.grade n).1)=flagSupport H.grade := by
  classical
  ext t
  simp only [flagSupport,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨n,rfl⟩; exact ⟨E.old n,rfl⟩
  · rintro ⟨c,rfl⟩
    have ex:Nonempty (E.layout.Letter c) := by
      by_contra he
      haveI:IsEmpty (E.layout.Letter c):=not_nonempty_iff.mp he
      have h:=E.layout.traces (H.block i) c
      simp only [Finset.univ_eq_empty,Finset.sum_empty] at h
      exact (traceTable_pos H i c).ne' h.symm
    obtain ⟨l⟩:=ex
    exact ⟨E.index ⟨c,l⟩,by change H.grade (E.index.symm (E.index _)).1=_; rw [E.index.symm_apply_apply]⟩

end NeutralEvidence

/-- The neutral family produces a single finite normalized faithful helper
on external grade × real log charge. Explicit equality on every row and every
Cartesian augmented sector is retained. This is the complete quantum
preparation step for applying the (n−1)-state selected-grade induction. -/
theorem quantum_neutral_augmentation (P:Table I X) (Q:Table I Y) (a:X→G) (b:Y→G) (H:Flags I G)
    (i j:I) (U:Set G) (hp:Positive P) (hq:Positive Q) (hs:∀t∈U,quantumSector P Q a b H t)
    (hn:∀t∈U,AtomsNeutral P Q a b H i j t) :
    ∃R:Flags I (G×ℝ), flagSupport (fun n=>(R.grade n).1)=flagSupport H.grade ∧
      (∀h t,flagMass (fun n=>(R.grade n).1) (traceTable R) h t=flagMass H.grade (traceTable H) h t) ∧
      (∀n,R.block i n=(Real.exp (R.grade n).2:ℂ) • R.block j n) ∧
      ∀t∈U,∀s:ℝ,quantumSector P Q (pairAug a P i j) (pairAug b Q i j) R (t,s) := by
  let E:=evidence_of_sectors P Q a b H i j U hp hq hs hn
  exact ⟨E.refined,E.projected_support,E.projected_masses,E.refined_ratio,fun t ht s=>E.refined_quantum ⟨t,ht⟩ s⟩
end Release007.Graded
#print axioms Release007.Graded.quantum_neutral_augmentation