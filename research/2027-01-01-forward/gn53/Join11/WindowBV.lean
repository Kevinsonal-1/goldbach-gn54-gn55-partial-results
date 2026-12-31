import Convolution
open AnalyticNumberTheory.PrimeDistribution Finset
open scoped Classical
noncomputable section
namespace GN53.ChenMean
set_option maxHeartbeats 1400000

def ap (a : ℕ → ℂ) (X U q r : ℕ) :=
  ∑ i ∈ Ioc U (X/U), ∑ j ∈ (Ioc U X).filter (· ≤ X/i),
    if i*j ≡ r [MOD q] then a i * col j else (0:ℂ)

lemma ortho {q r : ℕ} (hq : 1 ≤ q) (hr : r.Coprime q)
    (a : ℕ → ℂ) (X U : ℕ) :
    ap a X U q r = (q.totient:ℂ)⁻¹ *
      ∑ χ : DirichletCharacter ℂ q, star (χ r) * box a col X U q χ := by
  have h (i j : ℕ) :
      (if i*j ≡ r [MOD q] then a i * col j else (0:ℂ)) =
      (q.totient:ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q,
        star (χ r)*((a i*χ i)*(col j*χ j)) := by
    have hh := sum_filter_modEq_eq_inv_totient_mul_sum_char
      (by omega : q ≠ 0) hr {i*j} (fun _ => a i * col j)
    rw [sum_filter,sum_singleton] at hh
    rw [hh]
    congr 1
    apply sum_congr rfl
    intro χ _
    rw [sum_singleton,Nat.cast_mul,map_mul]
    ring
  unfold ap
  simp_rw [h,←mul_sum]
  congr 1
  conv_lhs =>
    enter [2,i]
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun χ _ => ?_
  unfold box cutoffCharacterBilinear characterPolynomial
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_sum,mul_sum]

def residual (a : ℕ → ℂ) (X U q r : ℕ) :=
  ap a X U q r - (q.totient:ℂ)⁻¹ * box a col X U q 1

lemma residual_le {q r : ℕ} (hq : 1 ≤ q) (hr : r.Coprime q)
    (a : ℕ → ℂ) (X U : ℕ) :
    ‖residual a X U q r‖ ≤ (q.totient:ℝ)⁻¹ * other a col X U q := by
  have hs : (1 : DirichletCharacter ℂ q) r = 1 :=
    MulChar.one_apply ((ZMod.isUnit_iff_coprime r q).mpr hr)
  unfold residual
  rw [ortho hq hr,←mul_sub,←add_sum_erase univ
    (fun χ : DirichletCharacter ℂ q => star (χ r) * box a col X U q χ)
    (mem_univ 1),hs,star_one,one_mul,add_sub_cancel_left,norm_mul,norm_inv,Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (by positivity)
  refine sum_le_sum fun χ _ => ?_
  rw [norm_mul,norm_star]
  exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)

/-- Any varying reduced residue; the weights may be chosen after the endpoints. -/
theorem window_bv (A H : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {X Y U Q : ℕ}, 2 ≤ U → 1 ≤ Real.log U → U ≤ Y → Y ≤ X → 1 ≤ Q →
    ∀ a : ℕ → ℂ, (∀ i, ‖a i‖ ≤ 1) →
    ∀ r : ℕ → ℕ, (∀ q ∈ Icc 1 Q, (r q).Coprime q) →
    ∑ q ∈ Icc 1 Q, ‖residual a X U q (r q) - residual a Y U q (r q)‖ ≤
      cost C A H X U Q + cost C A H Y U Q := by
  obtain ⟨C,hC,h⟩ := nonprincipal A H
  refine ⟨C,hC,?_⟩
  intro X Y U Q hu hl hy hx hq a ha r hr
  refine le_trans ?_ (add_le_add (h hu hl (hy.trans hx) hq a ha) (h hu hl hy hq a ha))
  rw [← sum_add_distrib]
  exact sum_le_sum fun q hi => (norm_sub_le _ _).trans
    (add_le_add (residual_le (mem_Icc.mp hi).1 (hr q hi) _ _ _)
      (residual_le (mem_Icc.mp hi).1 (hr q hi) _ _ _))

#print axioms ortho
#print axioms residual_le
#print axioms window_bv
end GN53.ChenMean
