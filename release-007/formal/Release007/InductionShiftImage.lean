import Release007.InductionEmbedding

/-! Numeric collection of a positive probability on the image of a possibly
noninjective grade homomorphism. Required for the compressed neutral shift
distribution: all collisions are added, never dropped or counted twice. -/
noncomputable section
namespace Release007.Graded
open Induction
open scoped BigOperators Pointwise
variable {S A G:Type*} [Fintype S] [AddCommGroup A] [DecidableEq A] [AddCommGroup G] [DecidableEq G]

def imageWeight (a:S→G) (u:S→ℝ) (s:{t:G//t∈flagSupport a}) := fiberMass u a s.1

theorem imageWeight_pos (a:S→G) (u:S→ℝ) (hu:∀z,0<u z) (s:{t:G//t∈flagSupport a}) :
    0 < imageWeight a u s := by
  classical
  obtain ⟨z,_,hz⟩:=Finset.mem_image.mp s.2
  apply Finset.sum_pos'
  · intro x _; split
    · exact (hu x).le
    · exact le_rfl
  · exact ⟨z,Finset.mem_univ _,by simpa [hz] using hu z⟩

theorem imageWeight_sum (a:S→G) (u:S→ℝ) : (∑x:{t:G//t∈flagSupport a},imageWeight a u x)=∑z,u z := by
  classical
  calc _=∑x∈flagSupport a,fiberMass u a x:=Finset.sum_coe_sort _ _
       _=∑z,u z:=by
         have h:=sum_test_on_fibers u a (flagSupport a) (fun z=>Finset.mem_image.mpr ⟨z,Finset.mem_univ _,rfl⟩) (fun _=>1)
         simpa only [one_mul] using h.symm

theorem imageWeight_poly (a:S→G) (u:S→ℝ) :
    gradePoly (fun t:{g:G//g∈flagSupport a}=>t.1) (imageWeight a u)=gradePoly a u := by
  classical
  apply Finsupp.ext
  intro x
  rw [gradePoly_coeff,gradePoly_fiberMass]
  by_cases hx:x∈flagSupport a
  · let s:{g:G//g∈flagSupport a}:=⟨x,hx⟩
    rw [Finset.sum_eq_single s]
    · simp [s,imageWeight]
    · intro t _ hts
      have hne:t.1≠x:=fun he=>hts (Subtype.ext he)
      simp [hne]
    · simp
  · have hnone (z:S):a z≠x:=fun he=>hx (Finset.mem_image.mpr ⟨z,Finset.mem_univ _,he⟩)
    have hfalse (t:{g:G//g∈flagSupport a}):t.1≠x:=fun he=>hx (he ▸ t.2)
    simp [hfalse,fiberMass,hnone]

theorem support_image_shift (φ:A→+G) (B:Finset A) : flagSupport (fun z:{x:A//x∈B}=>φ z.1)=B.image φ := by
  classical
  ext g
  simp [flagSupport]

theorem project_poly (φ:A→+G) (a:S→A) (u:S→ℝ) : charProj φ 0 (gradePoly a u)=gradePoly (φ ∘ a) u := by
  simp only [charProj_gradePoly,AddMonoidHom.zero_apply,Real.exp_zero,one_mul]
end Release007.Graded
#print axioms Release007.Graded.imageWeight_poly
#print axioms Release007.Graded.imageWeight_sum