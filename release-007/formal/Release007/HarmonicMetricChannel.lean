import Release007.HarmonicMetric
/-! # Faithful metric flag equations and Euclidean capacity, including spectator rows -/
noncomputable section
open Matrix
open scoped Matrix MatrixOrder ComplexOrder BigOperators
namespace Release007.Harmonic
variable {D E F G : Type*} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
  [Fintype F] [DecidableEq F] [Fintype G] [DecidableEq G]

def metricRead (B : Operator D) (X : Matrix D F ℂ) : Matrix F D ℂ :=
  root (metricN B X) * (metricV B X)ᴴ
def metricK (B : Operator D) (X : Matrix D F ℂ) (C : Operator E) (Y : Matrix E G ℂ)
    (L : Matrix G F ℂ) : Matrix G F ℂ :=
  root (metricN C Y) * L * (root (metricN B X))⁻¹

theorem metricState_read (B : Operator D) (X : Matrix D F ℂ) (H : Operator D)
    (hb : B.PosDef) (hx : Xᴴ*X=1) :
    metricState B X H = metricRead B X * H * (metricRead B X)ᴴ := by
  simp only [metricState,metricRead,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    (root_pd _ (metricN_pd B hb X hx)).isHermitian.eq,Matrix.mul_assoc]

/-- The normalized state-reading matrices intertwine whenever the dual
adjoint ranges select this source, including when L=0. -/
theorem metric_read_link (B : Operator D) (X : Matrix D F ℂ) (hb : B.PosDef) (hx : Xᴴ*X=1)
    (C : Operator E) (Y : Matrix E G ℂ) (K : Matrix E D ℂ) (L : Matrix G F ℂ)
    (hdual : (metricV C Y)ᴴ*K=L*(metricV B X)ᴴ) :
    metricK B X C Y L * metricRead B X = metricRead C Y * K := by
  let R := root (metricN B X)
  have h := left_inv_of_pd R (root_pd _ (metricN_pd _ hb _ hx))
  unfold metricK metricRead
  simp only [Matrix.mul_assoc]
  rw [←Matrix.mul_assoc (root (metricN B X))⁻¹ (root (metricN B X)),h,Matrix.one_mul,hdual]

/-- The corrected physical isometries intertwine the *same* Kraus matrix,
so its norm/TNI is tested in ordinary Euclidean coordinates. -/
theorem metric_iso_link (B : Operator D) (X : Matrix D F ℂ)
    (C : Operator E) (Y : Matrix E G ℂ) (hc : C.PosDef) (hy : Yᴴ*Y=1)
    (K : Matrix E D ℂ) (L : Matrix G F ℂ) (hfor : K*metricW B X=metricW C Y*L) :
    K * metricIso B X = metricIso C Y * metricK B X C Y L := by
  have h := left_inv_of_pd _ (root_pd _ (metricN_pd _ hc _ hy))
  unfold metricK metricIso
  rw [←Matrix.mul_assoc K _ _,hfor]
  simp only [Matrix.mul_assoc]
  rw [←Matrix.mul_assoc (root (metricN C Y))⁻¹ (root (metricN C Y)),h,Matrix.one_mul]

/-- Formula (24) intertwines the entire row equation, no commutation of the
spectator H with the anchor or its flags assumed. -/
theorem metric_branch_state (B : Operator D) (X : Matrix D F ℂ) (hb : B.PosDef) (hx : Xᴴ*X=1)
    (C : Operator E) (Y : Matrix E G ℂ) (hc : C.PosDef) (hy : Yᴴ*Y=1)
    (K : Matrix E D ℂ) (L : Matrix G F ℂ) (hdual : (metricV C Y)ᴴ*K=L*(metricV B X)ᴴ) (H : Operator D) :
    metricK B X C Y L * metricState B X H * (metricK B X C Y L)ᴴ =
      metricState C Y (K*H*Kᴴ) := by
  let J := metricK B X C Y L
  let Ri := metricRead B X
  let Ro := metricRead C Y
  have he : J*Ri=Ro*K := metric_read_link B X hb hx C Y K L hdual
  rw [metricState_read B X H hb hx,metricState_read C Y _ hc hy]
  change J*(Ri*H*Riᴴ)*Jᴴ=Ro*(K*H*Kᴴ)*Roᴴ
  calc
    _ = (J*Ri)*H*(J*Ri)ᴴ := by simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
    _ = (Ro*K)*H*(Ro*K)ᴴ := by rw [he]
    _ = _ := by simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]

/-- Preserving a source-to-output isometric embedding makes the pulled-back
TNI deficit an *exact compression* rather than an assumed norm bound. -/
theorem isometric_branches_tni {I : Type*} [Fintype I] {E G : I → Type*}
    [∀ i,Fintype (E i)] [∀ i,DecidableEq (E i)] [∀ i,Fintype (G i)] [∀ i,DecidableEq (G i)]
    (U : Matrix D F ℂ) (V : (i:I)→Matrix (E i) (G i) ℂ) (hu : Uᴴ*U=1) (hv : ∀ i,(V i)ᴴ*V i=1)
    (K : (i:I)→Matrix (E i) D ℂ) (L : (i:I)→Matrix (G i) F ℂ) (he : ∀i,K i*U=V i*L i)
    (htni : (1-∑i,(K i)ᴴ*K i).PosSemidef) : (1-∑i,(L i)ᴴ*L i).PosSemidef := by
  have h0 (i) : Uᴴ*((K i)ᴴ*K i)*U=(L i)ᴴ*L i := by
    calc
      _ = (K i*U)ᴴ*(K i*U) := by simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
      _ = (V i*L i)ᴴ*(V i*L i) := by rw [he]
      _ = _ := by rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (V i)ᴴ (V i),hv,Matrix.one_mul]
  have h := htni.conjTranspose_mul_mul_same U
  simpa only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,hu,Matrix.mul_sum,Matrix.sum_mul,h0] using h

end Release007.Harmonic
