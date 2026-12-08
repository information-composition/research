import Release007.HarmonicPhysicalMetric
import Release007.HarmonicInstrument
/-! # Positive multiplicity states and a genuine TNI instrument on every fixed reference/factor/charge sector -/
noncomputable section
open Matrix
open scoped Matrix ComplexOrder BigOperators
namespace Release007.Harmonic
section Assemble
variable {I X Y N:Type*} [Fintype X] [Fintype Y] [Fintype N]
variable {D:X→Type*} {E:Y→Type*} {F:X→Type*} {G:Y→Type*}
  [∀x,Fintype (D x)] [∀y,Fintype (E y)] [∀x,Fintype (F x)] [∀y,Fintype (G y)]
  [∀x,DecidableEq (D x)] [∀y,DecidableEq (E y)] [∀x,DecidableEq (F x)] [∀y,DecidableEq (G y)]

/-- Assemble one branch per original input, output and Kraus index, not one
independent copy for each raw summand. -/
theorem isometry_channel_cap (K:Channel D E N) (L:Channel F G N)
    (X₀:(x:X)→Matrix (D x) (F x) ℂ) (Y₀:(y:Y)→Matrix (E y) (G y) ℂ)
    (hx:∀x,(X₀ x)ᴴ*X₀ x=1) (hy:∀y,(Y₀ y)ᴴ*Y₀ y=1)
    (hl:∀x y n,K x y n*X₀ x=Y₀ y*L x y n) (hc:Capped K) : Capped L := by
  intro x
  have h₀ : (1-∑z:Y×N,(K x z.1 z.2)ᴴ*K x z.1 z.2).PosSemidef := by
    simpa only [channelEffect,Fintype.sum_prod_type] using hc x
  have h := isometric_branches_tni (X₀ x) (fun z:Y×N => Y₀ z.1) (hx x) (fun z => hy z.1)
    (fun z:Y×N => K x z.1 z.2) (fun z:Y×N => L x z.1 z.2) (fun z => hl x z.1 z.2) h₀
  simpa only [channelEffect,Fintype.sum_prod_type] using h

/-- No commutation or block diagonality is required of any spectator state. -/
theorem read_channel_rows (K:Channel D E N) (L:Channel F G N)
    (R:(x:X)→Matrix (F x) (D x) ℂ) (S:(y:Y)→Matrix (G y) (E y) ℂ)
    (hl:∀x y n,L x y n*R x=S y*K x y n)
    (A:I→(x:X)→Operator (D x)) (B:I→(y:Y)→Operator (E y)) (h:RowEvents A B K) :
    RowEvents (fun i x => R x*A i x*(R x)ᴴ) (fun i y => S y*B i y*(S y)ᴴ) L := by
  intro i y
  have f (x n) : L x y n*(R x*A i x*(R x)ᴴ)*(L x y n)ᴴ =
      S y*(K x y n*A i x*(K x y n)ᴴ)*(S y)ᴴ := calc
    _ = (L x y n*R x)*A i x*(L x y n*R x)ᴴ := by simp only [Matrix.mul_assoc,Matrix.conjTranspose_mul]
    _ = _ := by rw [hl];simp only [Matrix.mul_assoc,Matrix.conjTranspose_mul]
  simp only [f]
  rw [←h i y,Matrix.mul_sum,Matrix.sum_mul]
  simp only [Matrix.mul_sum,Matrix.sum_mul]

end Assemble
variable {I G J X Y N:Type} [Fintype X] [Fintype Y] [Fintype N]

/-- On one fixed common normalized type, one factor basis vector, and an
attained total charge profile, a single **actual** Kraus/TNI comparison exists
simultaneously for all physical occurrences and all rows. Absent input/output
raw groups contribute a zero-dimensional multiplicity space, hence no labels.
The type/scale profiles can in particular be the physical likelihood profiles
below. This conclusion never assumes scalar compressed states or compatible
metric Kraus operators. -/
theorem physical_sector_instrument
    (H:Graded.Flags I G) (b:I) (den:J→I) (src:X→Fin H.count) (dst:Y→Fin H.count)
    (p:Table I X) (q:Table I Y)
    (K:Channel (fun x => Fin (H.dim (src x))) (fun y => Fin (H.dim (dst y))) N) (ht:Capped K)
    (he:RowEvents (fun i x => (p i x:ℂ) • H.block i (src x)) (fun i y => (q i y:ℂ) • H.block i (dst y)) K)
    (α:TupleType (poolOfFlags H b den).family.size (poolOfFlags H b den).family.normed)
    (l:Fin ((poolOfFlags H b den).family.size α.out))
    (μi:X→J→ℝ) (μo:Y→J→ℝ) (γ:X→Y→J→ℝ) (hγ:∀x y j,0<γ x y j)
    (hm:∀x y j,μi x j=μo y j/γ x y j)
    (hphys:∀x y n j,(K x y n)ᴴ*((H.block (den j) (dst y))⁻¹*H.block b (dst y))=
      (γ x y j:ℂ) • (((H.block (den j) (src x))⁻¹*H.block b (src x))*(K x y n)ᴴ)) :
    let P := poolOfFlags H b den
    let Xf := fun x => P.sliceAt (src x) (α,μi x) l
    let Yf := fun y => P.sliceAt (dst y) (α,μo y) l
    ∃L:Channel (fun x => P.Group (src x) (α,μi x)) (fun y => P.Group (dst y) (α,μo y)) N,
    Capped L ∧ RowEvents (fun i x => (p i x:ℂ) • metricState (H.block b (src x)) (Xf x) (H.block i (src x)))
      (fun i y => (q i y:ℂ) • metricState (H.block b (dst y)) (Yf y) (H.block i (dst y))) L := by
  classical
  let P := poolOfFlags H b den
  let Bi := fun x => H.block b (src x)
  let Bo := fun y => H.block b (dst y)
  let Xf := fun x => P.sliceAt (src x) (α,μi x) l
  let Yf := fun y => P.sliceAt (dst y) (α,μo y) l
  have ex (x y n) := physical_multiplicity_branch H b den (src x) (dst y) α (μo y) (μi x)
    (γ x y) (hγ x y) (hm x y) (K x y n) (hphys x y n)
  choose L hL using ex
  let K' := fun x y n => metricK (Bi x) (Xf x) (Bo y) (Yf y) (L x y n)ᴴ
  let U := fun x => metricIso (Bi x) (Xf x)
  let V := fun y => metricIso (Bo y) (Yf y)
  let R := fun x => metricRead (Bi x) (Xf x)
  let S := fun y => metricRead (Bo y) (Yf y)
  refine ⟨K',isometry_channel_cap K K' U V (fun x => metricIso_isometry _ (H.faithful _ _) _ (P.sliceAt_iso _ _ _))
    (fun y => metricIso_isometry _ (H.faithful _ _) _ (P.sliceAt_iso _ _ _)) (fun x y n => (hL x y n l).1) ht,?_⟩
  have hrows := read_channel_rows K K' R S (fun x y n => (hL x y n l).2.1) _ _ he
  intro i y
  have val := hrows i y
  have ix (x:X) : metricState (Bi x) (Xf x) (H.block i (src x))=R x*H.block i (src x)*(R x)ᴴ :=
    metricState_read _ _ _ (H.faithful b _) (P.sliceAt_iso _ _ _)
  have iy : metricState (Bo y) (Yf y) (H.block i (dst y))=S y*H.block i (dst y)*(S y)ᴴ :=
    metricState_read _ _ _ (H.faithful b _) (P.sliceAt_iso _ _ _)
  change ∑x,∑n,K' x y n*((p i x:ℂ) • metricState (Bi x) (Xf x) (H.block i (src x)))*(K' x y n)ᴴ =
    (q i y:ℂ) • metricState (Bo y) (Yf y) (H.block i (dst y))
  simpa only [ix,iy,Matrix.mul_smul,Matrix.smul_mul] using val

/-- For a common total logarithmic charge, the raw scale at an occurrence
is forced by the original positive row ratio and the common reference weight;
therefore all pairs satisfy the compatibility relation used above. -/
lemma ratio_profiles (pi pb qi qb w:ℝ) (hp:0<pi) (hb:0<pb) (hq:0<qi) (hr:0<qb) :
    (pi/pb)*w=((qi/qb)*w)/((qi/qb)/(pi/pb)) := by
  field_simp [hp.ne',hb.ne',hq.ne',hr.ne']

end Release007.Harmonic

