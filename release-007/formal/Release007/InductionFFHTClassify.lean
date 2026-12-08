import Release007.InductionFFHTTypical
import Release007.FFHTTypes
/-! One source classifier on realized empirical types and per-row target
neighborhoods. These neighborhoods have a common fixed physical radius,
unrelated to n; target masks may freely overlap. -/
noncomputable section
open scoped BigOperators
open Set
namespace Release007.StrictRaw.FFHT
variable {I X Y:Type} [Fintype I] [Fintype X] [Fintype Y] [DecidableEq I] [DecidableEq X] [DecidableEq Y]
variable {p:Table I X} {q:Table I Y}
namespace TypicalWidth
variable (W:TypicalWidth p q)
def classify (u:X→ℝ):Option I:=
  if h:∃k:I,dist u (p k)<W.r then some h.choose else none
theorem near_unique {u:X→ℝ} {i k:I} (h:dist u (p i)<W.r) (s:dist u (p k)<W.r):i=k:=by
  by_contra ne
  have t:=dist_triangle (p i) u (p k)
  rw [dist_comm (p i) u] at t
  linarith only [t,W.apart i k ne,h,s]
theorem classify_iff (u:X→ℝ) (i:I):W.classify u=some i ↔ dist u (p i)<W.r:=by
  unfold classify;by_cases ex:∃k:I,dist u (p k)<W.r
  · rw [dif_pos ex,Option.some_inj]
    exact ⟨fun eq=>eq ▸ ex.choose_spec,fun near=>W.near_unique ex.choose_spec near⟩
  · rw [dif_neg ex];simp [show ¬dist u (p i)<W.r from fun h=>ex ⟨i,h⟩]
theorem classify_none (u:X→ℝ):W.classify u=none ↔ ∀i,W.r≤dist u (p i):=by
  constructor
  · intro hh i;by_contra! small
    have eq:=(W.classify_iff u i).2 small;rw [hh] at eq;cases eq
  · intro hall;unfold classify
    rw [dif_neg (show ¬∃k,dist u (p k)<W.r from fun ⟨k,h⟩=>(not_lt_of_ge (hall k)) h)]
def cls (n:ℕ):TypeClass X n→Option I:=fun t=>W.classify (empirical t)
def target (n:ℕ) (i:I):Finset (TypeClass Y n):=Finset.univ.filter (fun y=>dist (empirical y) (q i)<W.r)
@[simp] theorem mem_target {n:ℕ} {i:I} {y:TypeClass Y n}:y∈W.target n i ↔ dist (empirical y) (q i)<W.r:=by simp [target]
theorem cls_typical {n:ℕ} (i:I):
    classMass (classLaw p n) (W.cls n) i i=
      ∑x,if dist (empirical x) (p i)<W.r then classLaw p n i x else 0:=by
  unfold classMass cls;apply Finset.sum_congr rfl;intro x _;simp only [W.classify_iff]
theorem target_typical {n:ℕ} (i:I):
    maskMass (classLaw q n) (W.target n) i=
      ∑y,if dist (empirical y) (q i)<W.r then classLaw q n i y else 0:=by
  unfold maskMass target;rw [Finset.sum_filter]

/-- Exact one-letter logarithmic likelihood contrast; the multinomial
multiplicity cancels even at empirical distributions with zero coordinates. -/
theorem log_class (p:Table I X) (hp:Positive p) {n:ℕ} (hn:0<n) (i k:I) (x:TypeClass X n):
    Real.log (classLaw p n i x)-Real.log (classLaw p n k x)=(n:ℝ)*contrast p i k (empirical x):=by
  rw [classLaw_row,classLaw_row];exact type_log_ratio_linear (p i) (p k) hn x (fun z _=>hp i z) (fun z _=>hp k z)

theorem cross_atom (hp:Positive p) (hq:Positive q) {n:ℕ} (hn:0<n) (i k:I) (ne:i≠k)
    (x:TypeClass X n) (y:TypeClass Y n) (xx:W.cls n x=some k) (yy:y∈W.target n k):
    classLaw p n i x*classLaw q n k y ≤
      Real.exp (-(n:ℝ)*W.g)*(classLaw p n k x*classLaw q n i y):=by
  have px:=(W.classify_iff _ _).1 xx
  have qy:=W.mem_target.mp yy
  have h:=mul_le_mul_of_nonneg_left (W.cross i k ne _ _ px qy) (Nat.cast_nonneg n:0≤(n:ℝ))
  have l1:=log_class p hp hn i k x
  have l2:=log_class q hq hn k i y
  have pp:=classLaw_pos p hp n
  have pq:=classLaw_pos q hq n
  apply (Real.log_le_log_iff (mul_pos (pp _ _) (pq _ _)) (mul_pos (Real.exp_pos _) (mul_pos (pp _ _) (pq _ _)))).mp
  rw [Real.log_mul (pp _ _).ne' (pq _ _).ne',Real.log_mul (Real.exp_pos _).ne' (mul_pos (pp _ _) (pq _ _)).ne',
    Real.log_exp,Real.log_mul (pp _ _).ne' (pq _ _).ne']
  nlinarith only [h,l1,l2]

theorem cross_class (hp:Positive p) (hq:Positive q) (np:Normalized p) {n:ℕ} (hn:0<n)
    (i k:I) (ne:i≠k) (y:TypeClass Y n) (yy:y∈W.target n k):
    classMass (classLaw p n) (W.cls n) i k*classLaw q n k y ≤
      Real.exp (-(n:ℝ)*W.g)*classLaw q n i y:=by
  unfold classMass;rw [Finset.sum_mul]
  have bound(x:TypeClass X n):(if W.cls n x=some k then classLaw p n i x else 0)*classLaw q n k y≤
       (Real.exp (-(n:ℝ)*W.g)*classLaw q n i y)*classLaw p n k x:=by
    by_cases hx:W.cls n x=some k
    · simpa only [if_pos hx,mul_assoc,mul_left_comm,mul_comm] using W.cross_atom hp hq hn i k ne x y hx yy
    · rw [if_neg hx,zero_mul];exact (mul_pos (mul_pos (Real.exp_pos _) (classLaw_pos q hq n i y)) (classLaw_pos p hp n k x)).le
  have s:=Finset.sum_le_sum (s:=Finset.univ) (fun x _=>bound x)
  rw [←Finset.mul_sum,classLaw_normalized p np n k,mul_one] at s;exact s
end TypicalWidth
end Release007.StrictRaw.FFHT
#print axioms Release007.StrictRaw.FFHT.TypicalWidth.cross_class