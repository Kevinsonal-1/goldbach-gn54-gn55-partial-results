import Transfer
open Finset Real Filter GN53.Packets
open scoped Classical
noncomputable section
namespace GN53.ChenMean
set_option maxHeartbeats 1650000

theorem chen_uniform (A : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {X Y U Q n z : ℕ}, 2 ≤ U → 1 ≤ log U → U ≤ Y → Y ≤ X → X ≤ U^5 →
    1 ≤ Q → (log U)^(A+8)*Q ≤ √Y →
    0 < z → z^8 < n → (log U)^(A+8) ≤ z → ((log U)^(A+8))^2 ≤ U →
    ∀ a : ℕ → ℂ, (∀ i, ‖a i‖ ≤ 1) → (∀ i, a i ≠ 0 → Wide n i) →
    ∀ r : ℕ → ℕ, (∀ q ∈ Icc 1 Q, (r q).Coprime q) →
    ∑ q ∈ Icc 1 Q, ‖(ap a X U q (r q) - ap a Y U q (r q)) -
      (q.totient:ℂ)⁻¹ * (actualMass a X U - actualMass a Y U)‖ ≤ C*X/(log U)^A := by
  obtain ⟨K,hK,hg⟩ := polylog
  obtain ⟨C,hC,h⟩ := weighted_window (2*(A+8)) (A+8)
  let L := (12350+2*C)*K^8
  have hL : 0 < L := by unfold L; positivity
  refine ⟨2*L,by positivity,?_⟩
  intro X Y U Q n z hu hl hy hx hX hq hQ hz hn hz' hU a ha hm r hrq
  have hl' : 0 < log U := by linarith
  have hqY : Q ≤ Y := by
    have hh : (Q:ℝ) ≤ √Y := (le_mul_of_one_le_left (by positivity : 0 ≤ (Q:ℝ))
      (one_le_pow₀ hl)).trans hQ
    have hy' : (1:ℝ) ≤ Y := by exact_mod_cast (show 1 ≤ Y by omega)
    exact_mod_cast hh.trans (sqrt_le_self_iff.mpr (.inr hy'))
  have bound {t : ℕ} (ht : Y ≤ t) (htu : t ≤ X) :
      budget C (2*(A+8)) (A+8) t U Q z a ≤ L*X/(log U)^A := by
    obtain ⟨h₁,h₂⟩ := hg hu hl (htu.trans hX)
    have h₃ := simplify hC ha (by omega) hl (hy.trans ht) hq (hqY.trans ht) h₁ h₂
      hz' hU (hQ.trans (Real.sqrt_le_sqrt (Nat.cast_le.mpr ht)))
    have h₄ := h₃.trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr htu : (t:ℝ) ≤ X) (by positivity))
    rw [le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ (show 0 < (log U)^8 by positivity)
    rw [pow_add,mul_pow] at h₄
    unfold L
    linarith only [h₄]
  refine (h hu hl hy hx hq hz hn a ha hm r hrq).trans
    ((add_le_add (bound hx le_rfl) (bound le_rfl hx)).trans_eq ?_)
  ring

theorem gn53_uniform (A : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, 2^k ≤ n → n < 2*2^k →
    ∀ Q : ℕ, 1 ≤ Q → (log n)^(A+8)*Q ≤ √((n/2:ℕ):ℝ) →
    ∀ a : ℕ → ℂ, (∀ i, ‖a i‖ ≤ 1) → (∀ i, a i ≠ 0 → Wide n i) →
    ∀ r : ℕ → ℕ, (∀ q ∈ Icc 1 Q, (r q).Coprime q) →
    ∑ q ∈ Icc 1 Q,
      ‖(ap a (top k n) (cut k) q (r q) - ap a (low k n) (cut k) q (r q)) -
        (q.totient:ℂ)⁻¹ * (actualMass a (top k n) (cut k) - actualMass a (low k n) (cut k))‖ ≤
        C*n/(log n)^A := by
  obtain ⟨C,hC,h⟩ := chen_uniform A
  refine ⟨C*5^A,by positivity,?_⟩
  have ht : Tendsto (fun k => (cut k:ℝ)) atTop atTop := by
    apply (tendsto_natCast_atTop_atTop (R:=ℝ)).comp
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (4*b+4)] with k hk
    exact le_trans (show b ≤ k/4-1 by omega) Nat.lt_two_pow_self.le
  have hl := Real.tendsto_log_atTop.comp ht
  have he := (isLittleO_log_rpow_rpow_atTop ((3*(A+8):ℕ):ℝ)
    (by norm_num : (0:ℝ)<1)).tendsto_div_nhds_zero
  filter_upwards [eventually_ge_atTop (2200:ℕ),hl.eventually_ge_atTop 1,
    ht.eventually (he.eventually (gt_mem_nhds zero_lt_one))] with k hk hL hE n hn hu Q hq hQ a ha hm r hrq
  obtain ⟨h₀,hy,hx,h₁,h₂,_,_,hy'⟩ := scale hk hn hu
  have hp : 0 < (cut k:ℝ) := by exact_mod_cast (by omega : 0 < cut k)
  change 1 ≤ log (cut k) at hL
  change log (cut k) ^ ((3*(A+8):ℕ):ℝ) / (cut k:ℝ)^(1:ℝ) < 1 at hE
  rw [Real.rpow_one,Real.rpow_natCast,div_lt_one hp,mul_comm 3,pow_mul] at hE
  let z := 2^(k/9)
  let R := (log (cut k))^(A+8)
  have hr : 1 ≤ R := one_le_pow₀ hL
  have hz : z^8 < n := by
    refine lt_of_lt_of_le ?_ hn
    unfold z
    rw [←pow_mul]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have hzr : R ≤ z := by
    have hz' : cut k ≤ z^3 := by
      unfold cut z
      rw [←pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact le_of_pow_le_pow_left₀ (by decide : (3:ℕ)≠0) (by positivity) (hE.le.trans (by exact_mod_cast hz'))
  have hR : R^2 ≤ cut k := (pow_le_pow_right₀ hr (by decide : 2 ≤ 3)).trans hE.le
  have hL' := log_le_log hp (by exact_mod_cast hy.trans (hx.trans h₁) : (cut k:ℝ) ≤ n)
  have hq' : R*Q ≤ √((low k n:ℕ):ℝ) :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith : 0 ≤ log (cut k)) hL' _)
      (Nat.cast_nonneg Q)).trans (hQ.trans (sqrt_le_sqrt (Nat.cast_le.mpr hy')))
  refine (h h₀ hL hy hx (h₁.trans h₂) hq hq' (by unfold z; positivity) hz hzr hR a ha hm r hrq).trans ?_
  have hp' : 0 < (n:ℝ) := hp.trans_le (by exact_mod_cast hy.trans (hx.trans h₁))
  have hcap := log_le_log hp' (by exact_mod_cast h₂ : (n:ℝ) ≤ (cut k:ℝ)^5)
  rw [log_pow] at hcap
  norm_num at hcap
  have h₃ := pow_le_pow_left₀ (by linarith : 0 ≤ log n) hcap A
  rw [mul_pow] at h₃
  have hv : 0 < log (cut k) := by linarith
  have hv' : 0 < log n := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h₄ := mul_le_mul (Nat.cast_le.mpr h₁ : (top k n:ℝ) ≤ n) h₃
    (by positivity) (by positivity)
  linarith only [mul_le_mul_of_nonneg_left h₄ hC.le]


#print axioms chen_uniform
#print axioms gn53_uniform
end GN53.ChenMean
