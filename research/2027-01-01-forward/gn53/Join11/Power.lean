import Simplify
open AnalyticNumberTheory.PrimeDistribution Finset Real
open scoped Classical
noncomputable section
namespace GN53.ChenMean
set_option maxHeartbeats 1600000

lemma polylog :
    ∃ K : ℝ, 0 < K ∧ ∀ {X U : ℕ}, 2 ≤ U → 1 ≤ log U → X ≤ U^5 →
      1+log X ≤ K*log U ∧ tot X ≤ K*log U := by
  obtain ⟨C,hC,hs⟩ := sum_inv_totient_le_mul_log
  refine ⟨6+6*C,by positivity,?_⟩
  intro X U hu hl hx
  have hh : (X:ℝ)+2 ≤ (U:ℝ)^6 := by
    have h : 2 ≤ U^5 := hu.trans (Nat.le_self_pow (by decide) _)
    have hn := Nat.mul_le_mul_left (U^5) hu
    exact_mod_cast (show X+2 ≤ U^6 by rw [pow_succ]; omega)
  have h := log_le_log (by positivity) hh
  rw [log_pow] at h
  norm_num at h
  constructor
  · by_cases he : X=0
    · rw [he,Nat.cast_zero,log_zero]
      nlinarith
    have hp : (0:ℝ)<X := Nat.cast_pos.mpr (Nat.pos_of_ne_zero he)
    have h₁ := log_le_log hp (by exact_mod_cast hx : (X:ℝ) ≤ (U:ℝ)^5)
    rw [log_pow] at h₁
    norm_num at h₁
    nlinarith
  · exact (hs X).trans (by nlinarith [mul_le_mul_of_nonneg_left h hC.le])

/-- Arbitrary logarithmic saving for the actual moving residue. -/
theorem chen_bv (A : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {X Y U Q n z : ℕ}, 2 ≤ U → 1 ≤ log U → U ≤ Y → Y ≤ X → X ≤ U^5 →
    1 ≤ Q → (log U)^(A+8)*Q ≤ √Y →
    0 < z → z^8 < n → (log U)^(A+8) ≤ z → ((log U)^(A+8))^2 ≤ U →
    ∀ a : ℕ → ℂ, (∀ i, ‖a i‖ ≤ 1) → (∀ i, a i ≠ 0 → Wide n i) →
    ∑ q ∈ Icc 1 Q with n.Coprime q, ‖(ap a X U q n - ap a Y U q n) -
      (q.totient:ℂ)⁻¹ * (actualMass a X U - actualMass a Y U)‖ ≤ C*X/(log U)^A := by
  obtain ⟨K,hK,hg⟩ := polylog
  obtain ⟨C,hC,h⟩ := chen_ap (2*(A+8)) (A+8)
  let L := (12350+2*C)*K^8
  have hL : 0 < L := by unfold L; positivity
  refine ⟨2*L,by positivity,?_⟩
  intro X Y U Q n z hu hl hy hx hX hq hQ hz hn hz' hU a ha hm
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
  refine (h hu hl hy hx hq hz hn a ha hm).trans
    ((add_le_add (bound hx le_rfl) (bound le_rfl hx)).trans_eq ?_)
  ring

#print axioms polylog
#print axioms chen_bv
end GN53.ChenMean
