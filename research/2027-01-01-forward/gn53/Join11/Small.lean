import Induced
open AnalyticNumberTheory.PrimeDistribution Finset Real
open scoped Classical ArithmeticFunction.vonMangoldt
noncomputable section
namespace GN53.ChenMean
set_option maxHeartbeats 1500000

def col (n : ℕ) : ℂ := Λ n

lemma row_id {X U i d m : ℕ} (hi : i ∈ Ioc U (X/U)) (hu : 1 ≤ U)
    (ψ : DirichletCharacter ℂ d) (hd : d > 0) :
    characterPolynomial ((Ioc U X).filter (· ≤ X/i)) (mask m col) d ψ =
      psiChar (X/i:ℕ) (DirichletCharacter.changeLevel (dvd_mul_right d m) ψ) -
      psiChar U (DirichletCharacter.changeLevel (dvd_mul_right d m) ψ) := by
  have hi' := mem_Ioc.mp hi
  have hh : U ≤ X/i := (Nat.le_div_iff_mul_le (by omega : 0 < i)).mpr (by
    rw [mul_comm]; exact (Nat.le_div_iff_mul_le hu).mp hi'.2)
  unfold psiChar
  rw [Nat.floor_natCast,Nat.floor_natCast,
    ← sum_sdiff_eq_sub (Icc_subset_Icc le_rfl hh)]
  have eq : (Ioc U X).filter (· ≤ X/i) = Icc 1 (X/i) \ Icc 1 U := by
    have := Nat.div_le_self X i
    ext j
    simp only [mem_filter,mem_Ioc,mem_sdiff,mem_Icc]
    omega
  unfold characterPolynomial
  rw [eq]
  apply sum_congr rfl
  intro j _
  simpa only [Nat.mul_div_cancel_left _ hd,col] using
    ((mask_char (dvd_mul_right d m) ψ col j).symm.trans (mul_comm _ _))

def charge (Q X : ℕ) := log ((Q*Q:ℕ):ℝ) / log 2 * log X

theorem masked_SW (A H : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {Q X U y m d : ℕ}, 2 ≤ U → 1 ≤ log U → U ≤ y → y ≤ X →
      m ∈ Icc 1 Q → d ∈ Icc 2 Q → (d:ℝ) ≤ (log U)^H →
      ∀ ψ : DirichletCharacter ℂ d, ψ.IsPrimitive →
      ‖psiChar y (DirichletCharacter.changeLevel (dvd_mul_right d m) ψ)‖ ≤
        C/(log U)^A * y + charge Q X := by
  obtain ⟨C,hC,γ,hγ,he⟩ := norm_psiChar_siegelWalfisz H (by positivity)
  obtain ⟨K,hK,hk⟩ := log_rpow_mul_exp_neg_sqrt_log_le A hγ
  refine ⟨C*K,by positivity,?_⟩
  intro Q X U y m d hu hL huy hy hm hd hd' ψ hp
  obtain ⟨hm₁,hm₂⟩ := mem_Icc.mp hm
  obtain ⟨hd₁,hd₂⟩ := mem_Icc.mp hd
  have hu' : (2:ℝ) ≤ y := by exact_mod_cast hu.trans huy
  have h₀ : (1:ℝ) ≤ U := by exact_mod_cast (show 1 ≤ U by omega)
  have hl := log_le_log (by linarith : 0 < (U:ℝ)) (by exact_mod_cast huy : (U:ℝ) ≤ y)
  have hly := hL.trans hl
  have : NeZero d := ⟨by omega⟩
  have hne : ψ ≠ 1 := by
    intro h
    have hx : ψ.conductor = d := hp
    rw [h,DirichletCharacter.conductor_one] at hx
    omega
  have hs := he y d ψ hu' (by omega) (by rw [Real.rpow_natCast]
                                         exact hd'.trans (pow_le_pow_left₀ (by linarith) hl _)) hne
  have h₁ := hk hly
  rw [Real.rpow_natCast] at h₁
  have hs' : ‖psiChar y ψ‖ ≤ C*K/(log U)^A*y := by
    have h₂ := (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by linarith : 0 ≤ log U) hl A) (exp_pos _).le).trans h₁
    rw [div_mul_eq_mul_div,le_div_iff₀ (pow_pos (by linarith : 0 < log U) A)]
    exact (mul_le_mul_of_nonneg_right hs (by have : 0 < log U := by linarith
                                             positivity)).trans (by
      linarith only [mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ C*y)])
  have hpq : 1 ≤ d*m := Nat.mul_pos (by omega) hm₁

  have : NeZero (d*m) := ⟨by omega⟩
  let χ := DirichletCharacter.changeLevel (dvd_mul_right d m) ψ
  have hb := norm_psiChar_sub_primitive_le (by linarith : 1 ≤ (y:ℝ)) hpq χ
  rw [show psiChar y χ.primitiveCharacter = psiChar y ψ from
    psiChar_primitiveCharacter_changeLevel (dvd_mul_right d m) hp] at hb
  have ht : log ((d*m:ℕ):ℝ)/log 2 * log y ≤ charge Q X := by
    have htm : (1:ℝ) ≤ ((d*m:ℕ):ℝ) := by exact_mod_cast hpq
    have hty : (1:ℝ) ≤ y := by linarith
    exact mul_le_mul (div_le_div_of_nonneg_right
      (log_le_log (by linarith) (by exact_mod_cast Nat.mul_le_mul hd₂ hm₂))
      (log_pos one_lt_two).le) (log_le_log (by linarith) (by exact_mod_cast hy))
      (log_nonneg hty) (div_nonneg (log_nonneg (htm.trans (by exact_mod_cast Nat.mul_le_mul hd₂ hm₂)))
        (log_pos one_lt_two).le)
  have htri := norm_sub_norm_le (psiChar y χ) (psiChar y ψ)
  change ‖psiChar y χ‖ ≤ _
  linarith only [htri,hb,ht,hs']

def volume (X U : ℕ) := ∑ i ∈ Ioc U (X/U), ((X/i:ℕ):ℝ)

theorem small_box (A H : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {Q X U m d : ℕ}, 2 ≤ U → 1 ≤ log U → U ≤ X →
      m ∈ Icc 1 Q → d ∈ Icc 2 Q → (d:ℝ) ≤ (log U)^H →
      ∀ a : ℕ → ℂ, (∀ i, ‖a i‖ ≤ 1) →
      ∀ ψ : DirichletCharacter ℂ d, ψ.IsPrimitive →
      ‖box (mask m a) (mask m col) X U d ψ‖ ≤
      2*(C/(log U)^A)*volume X U + 2*charge Q X*((X/U:ℕ):ℝ) := by
  obtain ⟨C,hC,hs⟩ := masked_SW A H
  refine ⟨C,hC,?_⟩
  intro Q X U m d hu hl hx hm hd hd' a ha ψ hp
  have hmp := (mem_Icc.mp hm).1
  have hd₀ := (mem_Icc.mp hd).1
  have hq : 1 ≤ Q := hmp.trans (mem_Icc.mp hm).2
  have hc : 0 ≤ charge Q X := mul_nonneg (div_nonneg
    (log_nonneg (by exact_mod_cast (Nat.mul_pos hq hq))) (log_pos one_lt_two).le)
    (log_nonneg (by exact_mod_cast (show 1 ≤ X by omega)))
  have h₀ : 0 < log U := by linarith
  unfold box cutoffCharacterBilinear
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (b:=∑ i ∈ Ioc U (X/U), (2*(C/(log U)^A)*((X/i:ℕ):ℝ)+2*charge Q X)) ?_ ?_
  · refine sum_le_sum fun i hi => ?_
    have hi' := mem_Ioc.mp hi
    have hiy : U ≤ X/i := (Nat.le_div_iff_mul_le (by omega : 0 < i)).mpr (by
      rw [mul_comm]; exact (Nat.le_div_iff_mul_le (by omega : 0 < U)).mp hi'.2)
    rw [row_id hi (by omega) ψ (by omega),norm_mul,norm_mul]
    have hw : ‖mask m a i‖ ≤ 1 := by unfold mask; split; exact ha i; simp
    refine (mul_le_of_le_one_left (norm_nonneg _)
      ((mul_le_of_le_one_left (norm_nonneg _) hw).trans (ψ.norm_le_one _))).trans ((norm_sub_le _ _).trans ?_)
    have h₁ := hs hu hl hiy (Nat.div_le_self _ _) hm hd hd' ψ hp
    have h₂ := hs hu hl le_rfl hx hm hd hd' ψ hp
    have h₃ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hiy : (U:ℝ) ≤ (X/i:ℕ))
      (by positivity : 0 ≤ C/(log U)^A)
    linarith only [h₁,h₂,h₃]
  · rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,Nat.card_Ioc,mul_comm _ (2*charge Q X)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le _ _)) (by positivity))

#print axioms row_id
#print axioms masked_SW
#print axioms small_box
end GN53.ChenMean
