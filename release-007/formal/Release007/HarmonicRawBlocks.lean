import Release007.HarmonicIrreducibles
/-! # Concrete irreducible leaves and the forced pairing of transformed relative scales -/
noncomputable section
open Matrix
open scoped Matrix ComplexOrder BigOperators
namespace Release007.Harmonic
universe v
variable {J : Type v}

structure RawBlock (n : ℕ) (P : J → Operator (Fin n)) where
  size : ℕ
  positive : 0<size
  frame : Matrix (Fin n) (Fin size) ℂ
  isometry : frameᴴ*frame=1
  invariant : ∀j,P j*frame=frame*compress frame P j
  irreducible : Analytic.Schur.Irreducible (compress frame P)

lemma compress_frame_mul {D F G : Type*} [Fintype D] [Fintype F] (U : Matrix D F ℂ) (V : Matrix F G ℂ)
    (P : J → Operator D) : compress (U*V) P = compress V (compress U P) := by
  funext j
  simp only [compress,Matrix.conjTranspose_mul,Matrix.mul_assoc]

def RawBlock.into {n m : ℕ} (P : J → Operator (Fin n)) (U : Matrix (Fin n) (Fin m) ℂ)
    (hU : Uᴴ*U=1) (hi : ∀j,P j*U=U*compress U P j) (c : RawBlock m (compress U P)) : RawBlock n P where
  size := c.size
  positive := c.positive
  frame := U*c.frame
  isometry := by simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ U,hU,Matrix.one_mul,c.isometry]
  invariant := by
    intro j
    rw [←Matrix.mul_assoc,hi,Matrix.mul_assoc,c.invariant,compress_frame_mul,Matrix.mul_assoc]
  irreducible := (compress_frame_mul U c.frame P) ▸ c.irreducible

lemma compress_one {n : ℕ} (P : J → Operator (Fin n)) : compress 1 P = P := by
  funext j
  simp [compress]

def IrredTree.blocks {n P} (t : IrredTree (J:=J) n P) : List (RawBlock n P) :=
  match t with
  | @IrredTree.leaf _ n P hn hi =>
    [⟨n,hn,(1:Operator (Fin n)),by simp,fun j => by simp [compress],by rwa [compress_one]⟩]
  | .node _ _ _ _ U V hU hV _ _ hi hj left right =>
    (left.blocks.map (RawBlock.into _ U hU hi)) ++ (right.blocks.map (RawBlock.into _ V hV hj))

def RawBlock.projection {n P} (c : RawBlock (J:=J) n P) : Operator (Fin n) := c.frame*c.frameᴴ

lemma raw_into_projection {n m} (P : J → Operator (Fin n)) (U : Matrix (Fin n) (Fin m) ℂ)
    (hU) (hi) (l : List (RawBlock m (compress U P))) :
    ((l.map (RawBlock.into P U hU hi)).map RawBlock.projection).sum = U*(l.map RawBlock.projection).sum*Uᴴ := by
  induction l with
  | nil => simp
  | cons c l h =>
    simp only [List.map_cons,List.sum_cons,h,Matrix.mul_add,Matrix.add_mul,RawBlock.into,RawBlock.projection,
      Matrix.conjTranspose_mul,Matrix.mul_assoc]

theorem IrredTree.complete {n P} (t : IrredTree (J:=J) n P) : (t.blocks.map RawBlock.projection).sum=1 := by
  induction t with
  | leaf => simp [IrredTree.blocks,RawBlock.projection]
  | node hr hm hs ht U V hU hV ho hpart hi hj l r ihL ihR =>
    simpa only [IrredTree.blocks,List.map_append,List.sum_append,raw_into_projection,ihL,ihR,Matrix.mul_one] using hpart

def blockEntry {n m : ℕ} {P : J → Operator (Fin n)} {Q : J → Operator (Fin m)} (x : RawBlock (J:=J) n P) (y : RawBlock m Q) (Z : Matrix (Fin m) (Fin n) ℂ) :
    Matrix (Fin y.size) (Fin x.size) ℂ := y.frameᴴ * Z * x.frame

theorem block_intertwines {n m : ℕ} {P : J→Operator (Fin n)} {Q : J→Operator (Fin m)}
    (x : RawBlock n P) (y : RawBlock m Q) (hQ : ∀j,(Q j).PosDef)
    (Z : Matrix (Fin m) (Fin n) ℂ) (s : J → ℝ) (hZ : ∀j,Z*P j=(s j:ℂ) • (Q j*Z)) (j:J) :
    blockEntry x y Z * compress x.frame P j = (s j:ℂ) • (compress y.frame Q j * blockEntry x y Z) := by
  have hp := x.invariant j
  have hq := congrArg Matrix.conjTranspose (y.invariant j)
  have hc : (compress y.frame Q j).PosDef := (hQ j).conjTranspose_mul_mul_same (Release007.Induction.isoFrame_injective y.isometry)
  simp only [Matrix.conjTranspose_mul,(hQ j).isHermitian.eq,hc.isHermitian.eq] at hq
  calc
    _ = y.frameᴴ*(Z*(x.frame*compress x.frame P j)) := by simp only [blockEntry,Matrix.mul_assoc]
    _ = y.frameᴴ*(Z*(P j*x.frame)) := congrArg (fun X => y.frameᴴ*(Z*X)) hp.symm
    _ = y.frameᴴ*((Z*P j)*x.frame) := by rw [Matrix.mul_assoc Z (P j)]
    _ = (s j:ℂ) • ((y.frameᴴ*Q j)*(Z*x.frame)) := by rw [hZ,Matrix.smul_mul,Matrix.mul_smul];simp only [Matrix.mul_assoc]
    _ = (s j:ℂ) • ((compress y.frame Q j*y.frameᴴ)*(Z*x.frame)) :=
      congrArg (fun X => (s j:ℂ) • (X*(Z*x.frame))) hq
    _ = _ := by simp only [blockEntry,Matrix.mul_assoc]

/-- Any nonzero actual block, after decomposition into irreducibles, enforces
all trace ratios and one simultaneous unitary equivalence on normalized tuples.
This is an obstruction for matrices with independent zero patterns across j. -/
theorem raw_pairing {n m : ℕ} {P : J→Operator (Fin n)} {Q : J→Operator (Fin m)}
    (x : RawBlock n P) (y : RawBlock m Q) (hP : ∀j,(P j).PosDef) (hQ : ∀j,(Q j).PosDef)
    (Z : Matrix (Fin m) (Fin n) ℂ) (s : J → ℝ) (hpos : ∀j,0<s j) (hZ : ∀j,Z*P j=(s j:ℂ) • (Q j*Z)) :
    blockEntry x y Z=0 ∨ (x.size=y.size ∧ ∃ (c:ℝ) (U : Matrix (Fin y.size) (Fin x.size) ℂ),
      0<c ∧ blockEntry x y Z=(c:ℂ) • U ∧ Uᴴ*U=1 ∧ U*Uᴴ=1 ∧
      (∀j,meanTrace (compress x.frame P j)=s j*meanTrace (compress y.frame Q j)) ∧
      (∀j,traceNormalized (compress y.frame Q j)=U*traceNormalized (compress x.frame P j)*Uᴴ)) := by
  classical
  by_cases hz : blockEntry x y Z=0
  · exact Or.inl hz
  haveI : Nonempty (Fin x.size) := ⟨⟨0,x.positive⟩⟩
  haveI : Nonempty (Fin y.size) := ⟨⟨0,y.positive⟩⟩
  right
  simpa only [Fintype.card_fin] using scaled_irreducible_intertwiner (compress x.frame P) (compress y.frame Q)
    (fun j => (hP j).conjTranspose_mul_mul_same (Release007.Induction.isoFrame_injective x.isometry))
    (fun j => (hQ j).conjTranspose_mul_mul_same (Release007.Induction.isoFrame_injective y.isometry))
    x.irreducible y.irreducible s hpos _ hz (block_intertwines x y hQ Z s hZ)

end Release007.Harmonic
