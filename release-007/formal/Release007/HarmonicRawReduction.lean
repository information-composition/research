import Release007.HarmonicRawTail
import Release007.HarmonicRawUnlift
/-! # Reduction of the raw strict theorem to precisely the normalized external strict theorem -/
noncomputable section
open scoped Pointwise BigOperators
namespace Release007.StrictRaw
open Harmonic
variable {I X Y:Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]

theorem equal_of_normalized (ffht:NormalizedComparison I) (p:Table I X) (q:Table I Y) (hp:Positive p) (hq:Positive q)
    (hm:∀i,mass p i=mass q i) (h:Tests p q):FaithfulReplacement p q:=by
  let c:=fun i=>(mass p i)⁻¹
  have hc(i):0<c i:=inv_pos.mpr (Finset.sum_pos (fun x _=>hp i x) Finset.univ_nonempty)
  let A:=scale c p
  let B:=scale c q
  have nA:Normalized A:=by
    intro i
    rw [show (∑x,A i x)=c i*mass p i from mass_scale c p i]
    exact inv_mul_cancel₀ (inv_pos.mp (hc i)).ne'
  have nB:Normalized B:=by
    intro i;rw [show (∑y,B i y)=c i*mass q i from mass_scale c q i,←hm i];exact inv_mul_cancel₀ (inv_pos.mp (hc i)).ne'
  apply unscale p q c hc
  apply ffht _ _ A B (pos_scale _ _ hc hp) (pos_scale _ _ hc hq) nA nB
  refine ⟨?_,ext_scaled p q hp hq c hc h.exterior,tropical_scaled p q hp hq c hc h.tropical,?_⟩
  · intro α hα
    rw [show Analytic.moment A α=_ from moment_scale c p hc hp α,show Analytic.moment B α=_ from moment_scale c q hc hq α]
    exact mul_lt_mul_of_pos_left (h.central α hα) (Real.exp_pos _)
  · intro i j hij
    change kl (scale c q) i j<kl (scale c p) i j
    rw [kl_scale c p hc hp,kl_scale c q hc hq,hm i]
    exact mul_lt_mul_of_pos_left (by linarith [h.entropy i j hij]) (hc i)

theorem central_power {C δ z g:ℝ} {N:ℕ} (δp:0<δ) (zp:0<z) (hg:g≤Real.exp (C*δ))
    (hz:z≤Real.exp (-δ/cost I)) (hN:C<(N:ℝ)/cost I):g*z^N<1:=by
  calc
    _ ≤ Real.exp (C*δ)*z^N:=mul_le_mul_of_nonneg_right hg (pow_nonneg zp.le _)
    _ ≤ Real.exp (C*δ)*(Real.exp (-δ/cost I))^N:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zp.le hz _) (Real.exp_pos _).le
    _ = Real.exp ((C-(N:ℝ)/cost I)*δ):=by rw [←Real.exp_nat_mul,←Real.exp_add];congr 1;ring
    _ < 1:=Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (sub_neg.mpr hN) δp)

theorem exterior_power {C κ t z g:ℝ} {N:ℕ} (ht:0<t) (hg:Real.exp (-C*t)≤g)
    (hz:Real.exp (t*κ)≤z) (hN:C<(N:ℝ)*κ):1<g*z^N:=by
  calc
    1 < Real.exp (((N:ℝ)*κ-C)*t):=Real.one_lt_exp_iff.mpr (mul_pos (sub_pos.mpr hN) ht)
    _ = Real.exp (-C*t)*(Real.exp (t*κ))^N:=by rw [←Real.exp_nat_mul,←Real.exp_add];congr 1;ring
    _ ≤ g*z^N:=mul_le_mul hg (pow_le_pow_left₀ (Real.exp_pos _).le hz _)
      (pow_nonneg (Real.exp_pos _).le _) ((Real.exp_pos _).le.trans hg)

set_option maxHeartbeats 1100000 in
theorem unit_deficit_of_normalized (ffht:NormalizedComparison I) (p:Table I X) (q:Table I Y)
    (hp:Positive p) (hq:Positive q) (hm:∀i,mass p i-mass q i=1)
    (he:ExteriorMoments p q) (ht:Tropical p q):FaithfulReplacement p q:=by
  classical
  obtain ⟨C,Cp,central,ext⟩:=all_gap_bounds p q hp hq hm he ht
  let κ:=3*tiltLen/cost I
  have hκ:0<κ:=div_pos (mul_pos (by norm_num) tiltLen_pos) cost_pos
  obtain ⟨m,hm₀⟩:=exterior_compact.bddBelow_image (hill_continuous p).continuousOn
  obtain ⟨ij,_,hm₁⟩:=Finset.univ.exists_max_image (fun ij:I×I=>kl q ij.1 ij.2-kl p ij.1 ij.2) Finset.univ_nonempty
  let E:=kl q ij.1 ij.2-kl p ij.1 ij.2
  obtain ⟨N,hn⟩:=exists_nat_gt (max (C*cost I) (max ((max C E)/κ) (-m/tiltLen)))
  have hNc:C<(N:ℝ)/cost I:=(lt_div_iff₀ cost_pos).mpr ((le_max_left _ _).trans_lt hn)
  have hNκ:max C E<(N:ℝ)*κ:=(div_lt_iff₀ hκ).mp ((le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt hn))
  have hNL:-m<(N:ℝ)*tiltLen:=(div_lt_iff₀ tiltLen_pos).mp ((le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hn))
  let D:=tensor (signal (I:=I)) N
  have dPos:Positive D:=tensor_pos _ signal_pos N
  have dN:Normalized D:=tensor_mass _ signal_norm N
  let A:=product p D
  let B:=trash (product q D)
  have pA:Positive A:=fun i z=>mul_pos (hp i z.1) (dPos i z.2)
  have pB:Positive B:=trash_pos _ (fun i z=>mul_pos (hq i z.1) (dPos i z.2))
  have masses(i):mass A i=mass B i:=by
    change mass (product p D) i=mass (trash (product q D)) i
    rw [mass_product,trash_mass,mass_product,show mass D i=1 from dN i,mul_one,mul_one]
    linarith [hm i]
  apply strip_spread p q D dPos dN (fun i=>by linarith [hm i])
  apply equal_of_normalized ffht A B pA pB masses
  have moments (α:I→ℝ):Analytic.moment A α-Analytic.moment B α=gap p q α*(Analytic.moment signal α)^N-1:=by
    change Analytic.moment (product p D) α-Analytic.moment (trash (product q D)) α=_
    rw [trash_moment,moment_product p D hp dPos,moment_product q D hq dPos,
      show Analytic.moment D α=(Analytic.moment signal α)^N from tensor_moment _ signal_pos _ α,gap]
    ring
  refine ⟨?_,?_,?_,?_⟩
  · intro α hα
    obtain ⟨a,_,ha⟩:=Finset.univ.exists_max_image α Finset.univ_nonempty
    have h:=central_power (simplex_gap_pos _ hα a) (Analytic.moment_pos signal α) (central α hα.1 a)
      (signal_central α hα.1 a (fun i=>ha i (Finset.mem_univ i))) hNc
    linarith [moments α]
  · intro V t ht'
    have h:=exterior_power ht' (ext V t ht') (signal_exterior V t) ((le_max_left _ _).trans_lt hNκ)
    linarith [moments (ray V t)]
  · intro β hβ y
    cases y with
    | some z =>
      obtain ⟨x,hx⟩:=ht β hβ z.1
      refine ⟨(x,z.2),?_⟩
      change Graded.score β (product q D) (z.1,z.2)<Graded.score β (product p D) (x,z.2)
      rw [ExteriorLayout.product_score β q D hq dPos,ExteriorLayout.product_score β p D hp dPos]
      linarith
    | none =>
      obtain ⟨V,rfl⟩:=(mem_dir_iff β).mp hβ
      obtain ⟨x,hx⟩:=hill_attained p (dir V)
      have hv:m≤hill p (dir V):=hm₀ (Set.mem_image_of_mem _ (dir_mem V))
      refine ⟨(x,repeatLetter V.apex N),?_⟩
      have ez:Graded.score (dir V) B none=0:=by simp [Graded.score,B,trash]
      rw [ez,show Graded.score (dir V) A (x,repeatLetter V.apex N)=_ from
        ExteriorLayout.product_score (dir V) p D hp dPos x _,←hx,
        show Graded.score (dir V) D (repeatLetter V.apex N)=_ from tensor_score_repeat _ signal_pos N _ _,
        signal_tropical]
      linarith
  · intro i j hij
    have hb:=hm₁ (i,j) (Finset.mem_univ _)
    change kl q i j-kl p i j≤E at hb
    have e:kl D i j=(N:ℝ)*κ:=by rw [show kl D i j=_ from tensor_kl _ signal_pos signal_norm N i j,signal_kl i j hij]
    change kl (trash (product q D)) i j<kl (product p D) i j
    rw [trash_kl,kl_product q D hq dPos,kl_product p D hp dPos,show mass D i=1 from dN i,mul_one,mul_one,e]
    have hh:E<(N:ℝ)*κ:=(le_max_right _ _).trans_lt hNκ
    nlinarith [show (mass p i-mass q i)*((N:ℝ)*κ)=(N:ℝ)*κ by rw [hm i,one_mul]]

/-- Publication Lemma 4.1. Only the actual, cited normalized strict theorem is passed as a hypothesis.
All raw strict inequalities are exactly those of the paper; in particular there is no central,
KL, uniform pre-asymptotic gap, normalized row, or ready-made spreading-table assumption. -/
theorem raw_of_normalized (ffht:NormalizedComparison I) (p:Table I X) (q:Table I Y) (hp:Positive p) (hq:Positive q)
    (hm:∀i,mass q i<mass p i) (he:ExteriorMoments p q) (ht:Tropical p q):FaithfulReplacement p q:=by
  let c:=fun i=>(mass p i-mass q i)⁻¹
  have hc(i):0<c i:=inv_pos.mpr (sub_pos.mpr (hm i))
  apply unscale p q c hc
  apply unit_deficit_of_normalized ffht (scale c p) (scale c q) (pos_scale c p hc hp) (pos_scale c q hc hq)
    _ (ext_scaled p q hp hq c hc he) (tropical_scaled p q hp hq c hc ht)
  intro i
  rw [mass_scale,mass_scale,←mul_sub]
  exact inv_mul_cancel₀ (sub_pos.mpr (hm i)).ne'

end Release007.StrictRaw
#print axioms Release007.StrictRaw.raw_of_normalized
