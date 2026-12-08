import Release007.InductionFlagChart
import Release007.InductionProjectionFrames

/-! Restrict a whole flag chart to any reducing isometric component.
It retains exactly the local flag pieces, with separate dimensions including
zero. No simultaneous diagonalization of the state matrices is assumed. -/
noncomputable section
namespace Release007.Induction.FlagChart
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder
variable {C D0 V:Type*} [Fintype C] [DecidableEq C] [Fintype D0] [DecidableEq D0] [Fintype V] [DecidableEq V]
  {D:C→Type*} [∀c,Fintype (D c)] [∀c,DecidableEq (D c)]

structure Cut (J:FlagChart C D V) (L:Matrix V D0 ℂ) where
  size : C→ℕ
  chart : FlagChart C (fun c=>Fin (size c)) D0
  original : (c:C)→Matrix (D c) (Fin (size c)) ℂ
  iso : ∀c,(original c)ᴴ*original c=1
  square : ∀c,L*chart.inc c=J.inc c*original c
  pull : ∀c,Lᴴ*J.inc c=chart.inc c*(original c)ᴴ
  localProj : ∀c,original c*(original c)ᴴ=(J.inc c)ᴴ*L*Lᴴ*J.inc c

theorem exists_cut (J:FlagChart C D V) (L:Matrix V D0 ℂ) (hl:Lᴴ*L=1)
    (hp:∀c,J.projection c*L=L*(Lᴴ*J.projection c*L)) : Nonempty (Cut J L) := by
  classical
  let P:=fun c=>J.projection c
  let Q:=fun c=>Lᴴ*P c*L
  have hp0 (c:C):(P c).IsHermitian := by
    change (J.inc c*(J.inc c)ᴴ)ᴴ=_
    simp only [P,projection,conjTranspose_mul,conjTranspose_conjTranspose]
  have hq0 (c:C):(Q c).IsHermitian := by
    change (Lᴴ*P c*L)ᴴ=_
    simp only [Q,conjTranspose_mul,conjTranspose_conjTranspose,(hp0 c).eq,Matrix.mul_assoc]
  have hp2 (c:C):P c*P c=P c := by
    change (J.inc c*(J.inc c)ᴴ)*(J.inc c*(J.inc c)ᴴ)=_
    simp only [P,projection,Matrix.mul_assoc,←Matrix.mul_assoc (J.inc c)ᴴ (J.inc c) _,J.gram,Matrix.one_mul]
  have hp3 (a b:C) (hab:a≠b):P a*P b=0 := by
    change (J.inc a*(J.inc a)ᴴ)*(J.inc b*(J.inc b)ᴴ)=0
    simp only [Matrix.mul_assoc,←Matrix.mul_assoc (J.inc a)ᴴ (J.inc b) _,J.orth a b hab,Matrix.zero_mul,Matrix.mul_zero]
  have hcomm (c:C):P c*L=L*Q c := hp c
  have hqq (a b:C):Q a*Q b=Lᴴ*(P a*P b)*L := by
    calc _=Lᴴ*P a*(L*Q b) := by simp only [Q,Matrix.mul_assoc]
         _=_ := by rw [←hcomm]; simp only [Matrix.mul_assoc]
  have hq2 (c:C):Q c*Q c=Q c := by rw [hqq,hp2]
  have hq3 (a b:C) (h:a≠b):Q a*Q b=0 := by rw [hqq,hp3 _ _ h,Matrix.mul_zero,Matrix.zero_mul]
  have htot:(∑c,Q c)=1 := by
    change (∑c,Lᴴ*J.projection c*L)=1
    rw [←Matrix.sum_mul,←Matrix.mul_sum]
    change Lᴴ*(∑c,J.inc c*(J.inc c)ᴴ)*L=1
    rw [J.resolve,Matrix.mul_one,hl]
  choose size U hu hU using (fun c=>projector_frame (Q c) (hq0 c) (hq2 c))
  have huL (c:C):Q c*U c=U c := by rw [←hU,Matrix.mul_assoc,hu,Matrix.mul_one]
  have huR (c:C):(U c)ᴴ*Q c=(U c)ᴴ := by rw [←hU,←Matrix.mul_assoc,hu,Matrix.one_mul]
  have huOff (a b:C) (h:a≠b):(U a)ᴴ*U b=0 := by
    calc _=((U a)ᴴ*Q a)*(Q b*U b) := by rw [huR,huL]
         _=(U a)ᴴ*(Q a*Q b)*U b := by simp only [Matrix.mul_assoc]
         _=0 := by rw [hq3 _ _ h,Matrix.mul_zero,Matrix.zero_mul]
  let f:=fun c=>(J.inc c)ᴴ*L*U c
  have sq (c:C):L*U c=J.inc c*f c := by
    calc _=L*(Q c*U c) := by rw [huL]
         _=P c*L*U c := by rw [hcomm c]; simp only [Matrix.mul_assoc]
         _=_ := by simp only [P,projection,f,Matrix.mul_assoc]
  have fiso (c:C):(f c)ᴴ*f c=1 := by
    calc _=(L*U c)ᴴ*(L*U c) := by rw [sq]; simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc,
                                                        ←Matrix.mul_assoc (J.inc c)ᴴ (J.inc c) _,J.gram,Matrix.one_mul]
         _=1 := by simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc,←Matrix.mul_assoc Lᴴ L _,hl,Matrix.one_mul,hu]
  have pr (c:C):f c*(f c)ᴴ=(J.inc c)ᴴ*L*Lᴴ*J.inc c := by
    calc _=(J.inc c)ᴴ*(L*Q c)*Lᴴ*J.inc c := by rw [←hU]; simp only [f,Matrix.conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
         _=(J.inc c)ᴴ*P c*L*Lᴴ*J.inc c := by rw [←hcomm]; simp only [Matrix.mul_assoc]
         _=_ := by simp only [P,projection,←Matrix.mul_assoc,J.gram,Matrix.one_mul]
  have pl (c:C):Lᴴ*J.inc c=U c*(f c)ᴴ := by
    have e:=congrArg Matrix.conjTranspose (hcomm c)
    simp only [conjTranspose_mul,(hp0 c).eq,(hq0 c).eq] at e
    calc _=Lᴴ*P c*J.inc c := by simp only [P,projection,Matrix.mul_assoc,J.gram,Matrix.mul_one]
         _=Q c*Lᴴ*J.inc c := by rw [e]
         _=_ := by rw [←hU]; simp only [f,Matrix.conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
  exact ⟨⟨size,⟨U,hu,huOff,by simpa only [hU] using htot⟩,f,fiso,sq,pl,pr⟩⟩

end Release007.Induction.FlagChart
#print axioms Release007.Induction.FlagChart.exists_cut