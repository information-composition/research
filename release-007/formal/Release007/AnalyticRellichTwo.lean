import Release007.AnalyticRellichBasis
/-! # Two-dimensional global Rellich theorem without using an external selection theorem

A fixed unitary diagonalizes the slope.  The off-diagonal coefficient is then
constant.  If it is nonzero a single explicit analytic eigenbasis works on the
whole real line, regardless of the relative diagonal slopes. -/
noncomputable section
open Matrix Unitary Set Complex
open scoped BigOperators Matrix ComplexConjugate
namespace Release007.Analytic.QuantumHinge
open ProjectorClass
namespace RellichTwo

abbrev M2 := Mat (Fin 2)

def pair (x y : ℝ) (z : ℂ) : M2 := !![(x:ℂ), z; conj z, (y:ℂ)]
def q (x y : ℝ) := (x-y)/2
def l (x y : ℝ) (z : ℂ) := q x y + Real.sqrt (q x y ^ 2 + Complex.normSq z)
def d (x y : ℝ) (z : ℂ) := Real.sqrt (l x y z ^ 2 + Complex.normSq z)
def u (x y : ℝ) (z : ℂ) : M2 :=
  !![(l x y z:ℂ)/(d x y z:ℂ), -z/(d x y z:ℂ); conj z/(d x y z:ℂ), (l x y z:ℂ)/(d x y z:ℂ)]
def val (x y : ℝ) (z : ℂ) : Fin 2→ℝ := ![y+l x y z,x-l x y z]

theorem d_pos (x y : ℝ) {z : ℂ} (hz : z≠0) : 0<d x y z :=
  Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (sq_nonneg _) (Complex.normSq_pos.2 hz))

theorem l_identity (x y : ℝ) (z : ℂ) : l x y z ^ 2 - (x-y)*l x y z=Complex.normSq z := by
  have h := Real.sq_sqrt (add_nonneg (sq_nonneg (q x y)) (Complex.normSq_nonneg z))
  dsimp only [l]
  linear_combination (norm := (dsimp [q];ring_nf)) h

theorem d_identity (x y : ℝ) (z : ℂ) : d x y z ^ 2=l x y z ^ 2+Complex.normSq z :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (Complex.normSq_nonneg _))

theorem u_unitary (x y : ℝ) {z : ℂ} (hz : z≠0) : u x y z ∈ unitary M2 := by
  have hd : (d x y z:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (d_pos x y hz).ne'
  have hD : (d x y z:ℂ)^2=(l x y z:ℂ)^2+↑(Complex.normSq z) := by exact_mod_cast d_identity x y z
  apply Matrix.mem_unitaryGroup_iff'.2
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [u,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply,Matrix.star_apply,Complex.star_def] <;>
    field_simp <;> first | ring1 | linear_combination hD | linear_combination -hD |
      linear_combination hD + Complex.mul_conj z | linear_combination -hD + Complex.mul_conj z

def uni (x y : ℝ) {z : ℂ} (hz : z≠0) : unitary M2 := ⟨u x y z,u_unitary x y hz⟩

theorem intertwines (x y : ℝ) {z : ℂ} (hz : z≠0) :
    pair x y z * u x y z=u x y z * diagonalPencil (val x y z) := by
  have hd : (d x y z:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (d_pos x y hz).ne'
  have hL : (l x y z:ℂ)^2-((x:ℂ)-y)*l x y z=↑(Complex.normSq z) := by exact_mod_cast l_identity x y z
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pair,u,val,diagonalPencil,Matrix.mul_apply,Fin.sum_univ_two,Matrix.diagonal_apply] <;>
    field_simp <;> first | ring1 | linear_combination hL | linear_combination -hL |
      linear_combination hL + Complex.mul_conj z | linear_combination -hL + Complex.mul_conj z |
      linear_combination hL - Complex.mul_conj z

theorem diagonalizes (x y : ℝ) {z : ℂ} (hz : z≠0) :
    pair x y z=conjStarAlgAut ℂ M2 (uni x y hz) (diagonalPencil (val x y z)) := by
  let V := uni x y hz
  have h : pair x y z * (V:M2)=(V:M2)*diagonalPencil (val x y z) := intertwines x y hz
  change pair x y z=(V:M2)*diagonalPencil (val x y z)*(↑(star V):M2)
  rw [←h,mul_assoc,coe_mul_star_self,mul_one]


private theorem l_an {x y : ℝ→ℝ} {t : ℝ} (hx : AnalyticAt ℝ x t) (hy : AnalyticAt ℝ y t)
    {z : ℂ} (hz : z≠0) : AnalyticAt ℝ (fun s=>l (x s) (y s) z) t := by
  have hq : AnalyticAt ℝ (fun s=>q (x s) (y s)) t := (hx.sub hy).div_const
  exact hq.add (real_sqrt_analytic ((hq.pow 2).add analyticAt_const)
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (Complex.normSq_pos.2 hz)))

private theorem d_an {x y : ℝ→ℝ} {t : ℝ} (hx : AnalyticAt ℝ x t) (hy : AnalyticAt ℝ y t)
    {z : ℂ} (hz : z≠0) : AnalyticAt ℝ (fun s=>d (x s) (y s) z) t := by
  exact real_sqrt_analytic (((l_an hx hy hz).pow 2).add analyticAt_const)
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (Complex.normSq_pos.2 hz))

/-- Actual analytic eigenvectors of a 2×2 self-adjoint analytic family whose
off-diagonal coefficient is constant and nonzero. -/
def pairNonzero {x y : ℝ→ℝ} (hx : AnalyticOnNhd ℝ x univ) (hy : AnalyticOnNhd ℝ y univ)
    {z : ℂ} (hz : z≠0) : RellichData (fun t=>pair (x t) (y t) z) where
  vec t := uni (x t) (y t) hz
  val t := val (x t) (y t) z
  avec := by
    intro i j t ht
    have hl := (Complex.ofRealCLM.analyticAt _).comp (l_an (hx t ht) (hy t ht) hz)
    have hd := (Complex.ofRealCLM.analyticAt _).comp (d_an (hx t ht) (hy t ht) hz)
    have hd' : (d (x t) (y t) z:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (d_pos _ _ hz).ne'
    fin_cases i <;> fin_cases j
    · exact hl.div hd hd'
    · exact analyticAt_const.div hd hd'
    · exact analyticAt_const.div hd hd'
    · exact hl.div hd hd'
  aval := by
    intro i t ht
    fin_cases i
    · exact (hy t ht).add (l_an (hx t ht) (hy t ht) hz)
    · exact (hx t ht).sub (l_an (hx t ht) (hy t ht) hz)
  diagonalizes t := diagonalizes _ _ hz

def pairRellich {x y : ℝ→ℝ} (hx : AnalyticOnNhd ℝ x univ) (hy : AnalyticOnNhd ℝ y univ)
    (z : ℂ) : RellichData (fun t=>pair (x t) (y t) z) := by
  by_cases hz : z=0
  · subst z
    let a : ℝ→Fin 2→ℝ := fun t=>![x t,y t]
    have ha (i : Fin 2) : AnalyticOnNhd ℝ (fun t=>a t i) univ := by
      fin_cases i
      · exact hx
      · exact hy
    apply (diagonalRellich a ha).of_eq
    intro t; ext i j;fin_cases i <;> fin_cases j <;> simp [pair,a,diagonalPencil]
  · exact pairNonzero hx hy hz

theorem pair_entries (A : M2) (h : A.IsHermitian) :
    A=pair (A 0 0).re (A 1 1).re (A 0 1) := by
  ext i j;fin_cases i <;> fin_cases j
  · exact (h.coe_re_apply_self 0).symm
  · rfl
  · exact (h.apply 1 0).symm
  · exact (h.coe_re_apply_self 1).symm

/-- A globally analytic diagonalization of **every** Hermitian 2×2 affine
pencil, including degeneracies and repeated eigenvalues, with no Rellich axiom. -/
def affineRellich (A B : M2) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    RellichData (fun t : ℝ=>A-t • B) := by
  let V := hB.eigenvectorUnitary
  let e := conjStarAlgAut ℂ M2 V
  let A' := e.symm A
  let a := (A' 0 0).re; let b := (A' 1 1).re; let z := A' 0 1
  let s := hB.eigenvalues
  let x := fun t : ℝ=>a-t*s 0; let y := fun t : ℝ=>b-t*s 1
  have hx : AnalyticOnNhd ℝ x univ := fun _ _=>analyticAt_const.sub (analyticAt_id.mul analyticAt_const)
  have hy : AnalyticOnNhd ℝ y univ := fun _ _=>analyticAt_const.sub (analyticAt_id.mul analyticAt_const)
  have hb : e.symm B=diagonalPencil s := by
    rw [show e.symm=conjStarAlgAut ℂ _ (star V) from conjStarAlgAut_symm V]
    exact hB.conjStarAlgAut_star_eigenvectorUnitary
  have hs : A'.IsHermitian := by
    change IsSelfAdjoint (e.symm A)
    exact hA.isSelfAdjoint.map e.symm
  have ha : A'=pair a b z := pair_entries A' hs
  apply ((pairRellich hx hy z).rotate V).of_eq
  intro t
  apply e.symm.injective
  change e.symm (A-t • B)=e.symm (e (pair (x t) (y t) z))
  rw [e.symm_apply_apply,map_sub]
  have scale : e.symm (t • B)=t • e.symm B := by
    change e.symm ((t:ℂ) • B)=(t:ℂ) • e.symm B
    exact map_smul _ _ _
  rw [scale,hb,show e.symm A=A' from rfl,ha]
  ext i j;fin_cases i <;> fin_cases j <;>
    simp [pair,x,y,diagonalPencil,Complex.real_smul]

#print axioms pairRellich
#print axioms affineRellich

#print axioms diagonalizes
end RellichTwo
end Release007.Analytic.QuantumHinge