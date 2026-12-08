import Release007.HarmonicRawTests
/-! # Erasing the trash column of a normalized comparison gives an actual exact raw returned catalyst -/
noncomputable section
open scoped BigOperators
namespace Release007.StrictRaw
variable {I X Y F:Type} [Fintype I] [DecidableEq I] [Fintype X] [Fintype Y] [Fintype F]

def trash (p:Table I Y) : Table I (Option Y)
  | _,none=>1
  | i,some y=>p i y
theorem trash_pos (p:Table I Y) (h:Positive p):Positive (trash p):=by rintro i (_|y);exact zero_lt_one;exact h _ _
theorem trash_mass (p:Table I Y) (i:I):mass (trash p) i=1+mass p i:=by rw [mass,Fintype.sum_option];rfl
theorem trash_kl (p:Table I Y) (i j:I):kl (trash p) i j=kl p i j:=by
  simp only [kl,Fintype.sum_option,trash,Real.log_one,sub_self,mul_zero,zero_add]
theorem trash_moment (p:Table I Y) (α:I→ℝ):Analytic.moment (trash p) α=1+Analytic.moment p α:=by
  simp only [Analytic.moment,Fintype.sum_option,trash,Real.log_one,mul_zero,Finset.sum_const_zero,Real.exp_zero]

theorem unscale (p:Table I X) (q:Table I Y) (c:I→ℝ) (hc:∀i,0<c i)
    (h:FaithfulReplacement (scale c p) (scale c q)):FaithfulReplacement p q:=by
  obtain ⟨n,hn,R,K,hw,hR,he⟩:=h
  refine ⟨n,hn,R,K,⟨hw.nonneg,hw.normalized,hw.capacity,?_⟩,hR,?_⟩
  · intro i z
    have h₁:=hw.exactReturn i z
    simp only [product,scale,mul_assoc,←Finset.mul_sum] at h₁
    simpa only [product,mul_assoc] using (mul_left_cancel₀ (hc i).ne' h₁)
  · intro e
    exact he (fun i=>by change mass (scale c p) i=mass (scale c q) i;rw [mass_scale,mass_scale];exact congrArg (c i*·) (e i))

theorem recode [Nonempty F] (p:Table I X) (q:Table I Y) (D:Table I F) (K:(X×F)→(Y×F)→ℝ)
    (hD:Positive D) (hN:Normalized D) (hK:Substochastic K) (he:Converts (product p D) (product q D) K)
    (hbal:(∀i,mass p i=mass q i) → Stochastic K) : FaithfulReplacement p q:=by
  let e:Fin (Fintype.card F)≃F:=(Fintype.equivFin F).symm
  let x:=(Equiv.refl X).prodCongr e
  let y:=(Equiv.refl Y).prodCongr e
  let K' z w:=K (x z) (y w)
  refine ⟨Fintype.card F,Fintype.card_pos,fun i j=>D i (e j),K',⟨fun i j=>(hD i _).le,
    fun i=>(e.sum_comp (D i)).trans (hN i),⟨fun z w=>hK.1 _ _,?_⟩,?_⟩,fun i j=>hD _ _,?_⟩
  · intro z
    exact (y.sum_comp (K (x z))).trans_le (hK.2 _)
  · intro i w
    exact (x.sum_comp (fun z=>product p D i z*K z (y w))).trans (he i _)
  · intro h
    exact ⟨fun z w=>hK.1 _ _,fun z=>(y.sum_comp (K (x z))).trans ((hbal h).2 _)⟩

theorem strip_spread [Nonempty I] [Nonempty F] (p:Table I X) (q:Table I Y) (D:Table I F) (hD:Positive D)
    (hN:Normalized D) (hdef:∀i,mass q i<mass p i)
    (h:FaithfulReplacement (product p D) (trash (product q D))) : FaithfulReplacement p q:=by
  classical
  obtain ⟨n,hn,R,K,hw,hR,hbal⟩:=h
  haveI:Nonempty (Fin n):=⟨⟨0,hn⟩⟩
  let M:=product D R
  let src:(X×(F×Fin n))≃((X×F)×Fin n):=(Equiv.prodAssoc X F (Fin n)).symm
  let nontrash:(Y×(F×Fin n))≃((Y×F)×Fin n):=(Equiv.prodAssoc Y F (Fin n)).symm
  let pr:(Y×(F×Fin n))→(Option (Y×F)×Fin n):=fun w=>(some (nontrash w).1,(nontrash w).2)
  let K' z w:=K (src z) (pr w)
  apply recode p q M K' (fun i z=>mul_pos (hD i z.1) (hR i z.2))
  · intro i
    change mass (product D R) i=1
    rw [mass_product,show mass D i=1 from hN i,show mass R i=1 from hw.normalized i,one_mul]
  · refine ⟨fun z w=>hw.capacity.1 _ _,?_⟩
    intro z
    have he:(∑w,K' z w)=∑w:(Y×F)×Fin n,K (src z) (some w.1,w.2):=nontrash.sum_comp (fun w=>(K (src z) (some w.1,w.2)))
    rw [he,Fintype.sum_prod_type]
    have budget:=hw.capacity.2 (src z)
    rw [Fintype.sum_prod_type,Fintype.sum_option] at budget
    have hh:0≤∑j,K (src z) (none,j):=Finset.sum_nonneg (fun j _=>hw.capacity.1 _ _)
    linarith
  · intro i w
    have hs:=hw.exactReturn i (pr w)
    have eq: (∑z,product p M i z*K' z w)=∑x,product (product p D) R i x*K x (pr w):=by
      rw [←src.sum_comp (fun x=>product (product p D) R i x*K x (pr w))]
      apply Finset.sum_congr rfl;intro z _
      change p i z.1*(D i z.2.1*R i z.2.2)*_=((p i z.1*D i z.2.1)*R i z.2.2)*_
      ring
    rw [eq,hs]
    change q i w.1*D i w.2.1*R i w.2.2=q i w.1*(D i w.2.1*R i w.2.2)
    ring
  · intro hm
    obtain ⟨i⟩:=‹Nonempty I›
    exact False.elim ((hdef i).ne (hm i).symm)

end Release007.StrictRaw

