import Release007.InductionNeutralSelected
import Release007.InductionShiftImage
import Release007.InductionForget

/-! Full neutral-pair secondary factor (§7.3 Eqs. (41)–(43)). The only
inductive dependency is the genuine smaller-state selected-grade statement.
No postulated CP recovery, matrix splits, omitted-row corrections, or
unnormalized/collision-free projected shifts. -/
noncomputable section
namespace Release007.Graded
open Matrix Induction Module
open scoped BigOperators Pointwise
set_option maxHeartbeats 1400000
variable {I X Y G:Type*} [Fintype I] [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
  [AddCommGroup G] [DecidableEq G]

theorem neutral_secondary_sum [IsTorsionFree ℤ (G×ℝ)]
    (ih:SelectedGradeStatement (Fintype.card I)) (P:Table (I⊕Unit) X) (Q:Table (I⊕Unit) Y)
    (a:X→G) (b:Y→G) (H:Flags (I⊕Unit) G) (j:I) (U:Set G)
    (hp:Positive P) (hq:Positive Q) (hs:∀t∈U,quantumSector P Q a b H t)
    (hn:∀t∈U,AtomsNeutral P Q a b H (.inr ()) (.inl j) t) :
    SelectedReplacement P Q a b H U := by
  classical
  let i:I⊕Unit:=.inr ()
  let J:I⊕Unit:=.inl j
  let ap:=pairAug a P i J
  let bp:=pairAug b Q i J
  let φ:G×ℝ→+G:=AddMonoidHom.fst G ℝ
  let χ:G×ℝ→+ℝ:=AddMonoidHom.snd G ℝ
  let V:Set (G×ℝ):=φ ⁻¹' U
  obtain ⟨T,hta,htm,hpair,hcp⟩:=quantum_neutral_augmentation P Q a b H i J U hp hq hs hn
  let P0:Table I X:=fun h=>P (.inl h)
  let Q0:Table I Y:=fun h=>Q (.inl h)
  let T0:=T.pullRows (Sum.inl:I→I⊕Unit)
  have sel : ∀v∈V,quantumSector P0 Q0 ap bp T0 v := by
    rintro ⟨t,s⟩ ht
    exact quantum_restrict_rows P Q ap bp T (t,s) _ (hcp t ht s)
  have ss:=selected_torsionfree ih P0 Q0 ap bp T0 V (fun h=>hp (.inl h)) (fun h=>hq (.inl h)) sel
  obtain ⟨B,hnB,u,hu,hun,n,hnn,g,R,hR,hRn,hSup,hM,hS⟩:=ss
  let Z:Type _ := {v:G×ℝ//v∈B}
  haveI:Nonempty Z:=hnB.to_subtype
  haveI:Nonempty (Fin n):=⟨⟨0,hnn⟩⟩
  let d:Z→G×ℝ:=Subtype.val
  let ext:Z→G:=φ ∘ d
  let C:=flagSupport ext
  let R1:Table (I⊕Unit) (Fin n):=Sum.elim R (fun _=>tiltRow (R j) g χ)
  let u1:Table (I⊕Unit) Z:=Sum.elim u (fun _=>tiltRow (u j) d χ)
  have hRu : Positive R1 ∧ Normalized R1:=restored_rows_probability R hR hRn g j (fun _:Unit=>χ)
  have huu : Positive u1 ∧ Normalized u1:=restored_rows_probability u hu hun d j (fun _:Unit=>χ)
  let v:Table (I⊕Unit) {x:G//x∈C}:=fun h=>imageWeight ext (u1 h)
  have vpos : Positive v:=fun h=>imageWeight_pos ext _ (huu.1 h)
  have vnorm:Normalized v:=fun h=>(imageWeight_sum ext _).trans (huu.2 h)
  have hc:C=B.image φ:=support_image_shift φ B
  have hproj (h:I⊕Unit) : gradePoly (φ ∘ T.grade) (traceTable T h)=gradePoly H.grade (traceTable H h) := by
    apply Finsupp.ext; intro t
    rw [gradePoly_fiberMass,gradePoly_fiberMass]; exact htm h t
  have htilt (x:Fin T.count):Real.exp (χ (T.grade x))*traceTable T J x=traceTable T i x := by
    have hh:=congrArg (fun M:Operator (Fin (T.dim x))=>M.trace.re) (hpair x)
    simpa only [χ,traceTable,Matrix.trace_smul,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero] using hh.symm
  have htz : tiltMass (traceTable T J) T.grade χ=1 := by
    unfold tiltMass
    exact (Finset.sum_congr rfl (fun x _=>htilt x)).trans (T.normalized i)
  have hconv (h:I):gradePoly g (R h)=gradePoly T.grade (traceTable T (.inl h))*gradePoly d (u h) :=
    (mass_convolution_iff T0 B u g R h).mp (hM h)
  have masses (h:I⊕Unit) : ∀t,flagMass (φ ∘ g) R1 h t=paddedMass H C v h t := by
    apply (mass_convolution_iff H C v _ _ h).mpr
    have hv:gradePoly Subtype.val (v h)=gradePoly ext (u1 h):=imageWeight_poly ext (u1 h)
    rw [hv]
    cases h with
    | inl h =>
      have hh:=congrArg (charProj φ 0) (hconv h)
      simp only [map_mul,project_poly,hproj] at hh
      exact hh
    | inr h =>
      cases h
      have hh:=(projected_restored_distribution φ χ T.grade g d (traceTable T J) (R j) (u j) (hu j) htz (hconv j)).1
      simpa only [htilt,hproj] using hh
  refine ⟨C,hc ▸ hnB.image φ,v,vpos,vnorm,n,hnn,φ ∘ g,R1,hRu.1,hRu.2,?_,masses,?_⟩
  · rw [flagSupport_comp,hSup,image_minkowski,←flagSupport_comp,hc]
    change flagSupport (φ ∘ T.grade)+_=_
    rw [show flagSupport (φ ∘ T.grade)=flagSupport H.grade from hta]
  · intro t ht
    have allt (v:G×ℝ) (hv:φ v=t):classicalSector P Q ap bp g R1 v := by
      have hv':v∈erosion V B:=by
        intro z hz
        change φ (v-z)∈U
        rw [map_sub,hv]
        exact ht (φ z) (hc ▸ Finset.mem_image.mpr ⟨z,hz,rfl⟩)
      let p':Table Unit X:=fun _=>P i
      let q':Table Unit Y:=fun _=>Q i
      have pe (l:Unit) (x:X):p' l x=Real.exp (χ (ap x))*P0 j x := by
        change P i x=Real.exp (Real.log (P i x/P J x))*P J x
        rw [Real.exp_log (div_pos (hp i x) (hp J x))]; field_simp [(hp J x).ne']
      have qe (l:Unit) (y:Y):q' l y=Real.exp (χ (bp y))*Q0 j y := by
        change Q i y=Real.exp (Real.log (Q i y/Q J y))*Q J y
        rw [Real.exp_log (div_pos (hq i y) (hq J y))]; field_simp [(hq J y).ne']
      have hh:=classicalSector_restore P0 Q0 ap bp g R j (fun _:Unit=>χ) v p' q' pe qe (hS v hv')
      have eqp:Sum.elim P0 p'=P:=by funext x; rcases x with x|⟨⟩ <;> rfl
      have eqq:Sum.elim Q0 q'=Q:=by funext y; rcases y with y|⟨⟩ <;> rfl
      simpa only [eqp,eqq] using hh
    exact classical_forget_grade P Q ap bp g R1 φ t allt
end Release007.Graded
#print axioms Release007.Graded.neutral_secondary_sum