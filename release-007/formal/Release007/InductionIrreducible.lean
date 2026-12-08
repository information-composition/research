import Release007.InductionReducing

/-! End-to-end recursive simultaneous orthogonal decomposition: the result
contains concrete finite isometric matrices, orthogonal cross terms, complete
resolution of the identity, original branch intertwining, and irreducibility
on each output block. There is no hidden decomposition hypothesis. -/
noncomputable section
namespace Release007.Induction
open Matrix Module Release007.Analytic.Schur
open scoped BigOperators ComplexOrder

variable {D N : Type*} [Fintype D] [DecidableEq D]

structure IrredFrameCover (P : N→Operator D) where
  idx : Type
  [finiteIdx : Fintype idx]
  dim : idx→ℕ
  dim_pos : ∀b,0<dim b
  frame : (b:idx)→Matrix D (Fin (dim b)) ℂ
  iso : ∀b,(frame b)ᴴ*frame b=1
  orth : ∀b c:idx,b≠c→(frame b)ᴴ*frame c=0
  resolve : (∑ b,frame b*(frame b)ᴴ)=1
  intertwine : ∀ t b,P t*frame b=frame b*compress (frame b) P t
  irred : ∀ b,Analytic.Schur.Irreducible (compress (frame b) P)

attribute [instance] IrredFrameCover.finiteIdx

theorem compress_assoc {F E : Type*} [Fintype F] (U : Matrix D F ℂ) (V : Matrix F E ℂ)
    (P : N→Operator D) :
    compress (U*V) P = compress V (compress U P) := by
  funext n
  simp only [compress,Matrix.conjTranspose_mul,Matrix.mul_assoc]

private theorem nested_iso {F E : Type*} [Fintype F] [DecidableEq F] [DecidableEq E]
    (U : Matrix D F ℂ) (V : Matrix F E ℂ) (hu : Uᴴ*U=1) (hv : Vᴴ*V=1) :
    (U*V)ᴴ*(U*V)=1 := by
  calc
    _ = Vᴴ*(Uᴴ*U)*V := by simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
    _ = 1 := by rw [hu,Matrix.mul_one,hv]

private theorem nested_intertwine {F E : Type*} [Fintype F] [Fintype E]
    (U : Matrix D F ℂ) (V : Matrix F E ℂ) (P : N→Operator D) (t : N)
    (hu : P t*U=U*compress U P t) (hv : compress U P t*V=V*compress V (compress U P) t) :
    P t*(U*V)=(U*V)*compress (U*V) P t := by
  rw [←Matrix.mul_assoc,hu,Matrix.mul_assoc,hv,compress_assoc,Matrix.mul_assoc]

private theorem nested_cross {F E J L : Type*} [Fintype F] [Fintype E] (U : Matrix D F ℂ)
    (V : Matrix D E ℂ) (A : Matrix F J ℂ) (B : Matrix E L ℂ) :
    (U*A)ᴴ*(V*B)=Aᴴ*(Uᴴ*V)*B := by simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]

private theorem nested_resolve {F : Type*} [Fintype F] [DecidableEq F] (U : Matrix D F ℂ)
    (P : N→Operator F) (A : IrredFrameCover P) :
    (∑ b,(U*A.frame b)*(U*A.frame b)ᴴ)=U*Uᴴ := by
  calc
    _ = U*(∑ b,A.frame b*(A.frame b)ᴴ)*Uᴴ := by
      rw [Matrix.mul_sum,Matrix.sum_mul]
      exact Finset.sum_congr rfl fun b _ => by simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
    _ = _ := by rw [A.resolve,Matrix.mul_one]

def IrredFrameCover.join (P : N→Operator D) (S : ReducingSplit P)
    (A : IrredFrameCover (compress S.U P)) (B : IrredFrameCover (compress S.V P)) :
    IrredFrameCover P := by
  let n := Sum.elim A.dim B.dim
  let F : (i:A.idx⊕B.idx)→Matrix D (Fin (n i)) ℂ
    | .inl a => S.U*A.frame a
    | .inr b => S.V*B.frame b
  refine { idx:=A.idx⊕B.idx,dim:=n,dim_pos:=?_,frame:=F,iso:=?_,orth:=?_,resolve:=?_,intertwine:=?_,irred:=?_ }
  · rintro (a|b)
    · exact A.dim_pos a
    · exact B.dim_pos b
  · rintro (a|b)
    · exact nested_iso _ _ S.U_iso (A.iso a)
    · exact nested_iso _ _ S.V_iso (B.iso b)
  · rintro (a|b) (c|d) hn
    · change (S.U*A.frame a)ᴴ*(S.U*A.frame c)=0
      rw [nested_cross,S.U_iso,Matrix.mul_one,A.orth _ _ (fun he=>hn (congrArg Sum.inl he))]
    · change (S.U*A.frame a)ᴴ*(S.V*B.frame d)=0
      rw [nested_cross,S.orth,Matrix.mul_zero,Matrix.zero_mul]
    · have hh : S.Vᴴ*S.U=0 := by simpa only [Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_zero] using congrArg Matrix.conjTranspose S.orth
      change (S.V*B.frame b)ᴴ*(S.U*A.frame c)=0
      rw [nested_cross,hh,Matrix.mul_zero,Matrix.zero_mul]
    · change (S.V*B.frame b)ᴴ*(S.V*B.frame d)=0
      rw [nested_cross,S.V_iso,Matrix.mul_one,B.orth _ _ (fun he=>hn (congrArg Sum.inr he))]
  · rw [Fintype.sum_sum_type]
    exact (congrArg₂ (·+·) (nested_resolve S.U _ A) (nested_resolve S.V _ B)).trans S.resolve
  · rintro t (a|b)
    · exact nested_intertwine S.U _ P t (S.left_intertwines t) (A.intertwine t a)
    · exact nested_intertwine S.V _ P t (S.right_intertwines t) (B.intertwine t b)
  · rintro (a|b)
    · simpa only [F,compress_assoc] using A.irred a
    · simpa only [F,compress_assoc] using B.irred b

private def trivialIrredCover {k : ℕ} (hk : 0<k) (P : N→Operator (Fin k)) (h : Analytic.Schur.Irreducible P) :
    IrredFrameCover P where
  idx := PUnit
  dim _ := k
  dim_pos _ := hk
  frame _ := 1
  iso _ := by simp
  orth a b hn := (hn (Subsingleton.elim _ _)).elim
  resolve := by simp
  intertwine _ _ := by simp [compress]
  irred _ := by
    have he : compress (1:Operator (Fin k)) P=P := funext (fun i=>by simp [compress])
    rw [he]
    exact h

/-- Recursive termination is by strictly smaller positive Hilbert dimensions,
not by the size or number of matrices. Raw tuples may be infinite. -/
theorem simultaneous_irreducible (k : ℕ) (hk : 0<k) (P : N→Operator (Fin k)) (hp : StarClosed P) :
    Nonempty (IrredFrameCover P) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases ha : Analytic.Schur.Irreducible P
    · exact ⟨trivialIrredCover hk P ha⟩
    · obtain ⟨S⟩ := reducing_split P hp ha
      obtain ⟨A⟩ := ih S.l (by simpa using S.l_lt) S.l_pos (compress S.U P) (compress_closed _ P hp)
      obtain ⟨B⟩ := ih S.r (by simpa using S.r_lt) S.r_pos (compress S.V P) (compress_closed _ P hp)
      exact ⟨IrredFrameCover.join P S A B⟩

/-- The Hermitian binary-pencil case: fixed original finite common basis, every
irreducible component including repeated/multiplicity copies made explicit. -/
theorem simultaneous_hermitian (k : ℕ) (hk : 0<k) (P : N→Operator (Fin k)) (hp : ∀n,(P n).IsHermitian) :
    Nonempty (IrredFrameCover P) :=
  simultaneous_irreducible k hk P (fun n => ⟨n,(hp n).eq.symm⟩)

end Release007.Induction
#print axioms Release007.Induction.simultaneous_irreducible
#print axioms Release007.Induction.simultaneous_hermitian