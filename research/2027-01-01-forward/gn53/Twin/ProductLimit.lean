import Base9
import Wheel
-- Product argument adapted from Gain9.strong_floor using the elementary
-- Barycenter.Sifting.high_density estimate in Base9 (imports ANT).
namespace GN53.Slots
open Finset Real Barycenter.Sifting
noncomputable section
set_option maxHeartbeats 1800000
def unitsProd (A : Finset ℕ) := ∏ p ∈ A, (1-1/(p:ℝ))

lemma small_units {A : Finset ℕ} (hA : ∀ p ∈ A, Nat.Prime p) (hh : ∀ p ∈ A, p ≤ 16) :
    1/6 ≤ unitsProd A := by
  have hsub : A ⊆ (16:ℕ).primesLE := fun p hp => Nat.mem_primesLE.mpr ⟨hh p hp,hA p hp⟩
  have hs : 1/6 ≤ unitsProd (16:ℕ).primesLE := by
    rw [unitsProd,show (16:ℕ).primesLE = {2,3,5,7,11,13} by decide]
    norm_num
  refine hs.trans (prod_le_prod_of_subset_of_le_one₀ hsub ?_ (fun _ _ _ => by
    exact sub_le_self _ (by positivity)))
  intro i hi
  have h : (1:ℝ) ≤ i := by exact_mod_cast (Nat.mem_primesLE.mp hi).2.one_lt.le
  rw [sub_nonneg,div_le_iff₀ (by linarith : 0 < (i:ℝ))]
  linarith

lemma core_units {A : Finset ℕ} {z : ℕ} (hz : 16 ≤ z)
    (hA : ∀ p ∈ A, Nat.Prime p) (hh : ∀ p ∈ A, p ≤ z) :
    1/(18*log z) ≤ unitsProd A := by
  let T := A.filter fun l => 16 < l
  have hT : T ⊆ A := filter_subset _ _
  have h₁ := high_density T hz (fun i hi => hA i (hT hi))
    (fun i hi => (mem_filter.mp hi).2) (fun i hi => hh i (hT hi))
  have h₂ : 1/(27*(log z)^4) ≤ (unitsProd T)^4 := by
    rw [unitsProd,←prod_pow]
    refine h₁.trans (prod_le_prod₀ ?_ ?_)
    · intro i hi
      have h : (16:ℝ)< i := by exact_mod_cast (mem_filter.mp hi).2
      rw [sub_nonneg,div_le_iff₀ (by linarith : (0:ℝ)< i)]
      linarith
    intro i hi
    have h : (16:ℝ)< i := by exact_mod_cast (mem_filter.mp hi).2
    have h' : (1:ℝ)/i ≤ 1 := (div_le_iff₀ (by linarith : 0 < (i:ℝ))).mpr (by linarith)
    have hb := one_add_mul_le_pow (by linarith : -2 ≤ -((1:ℝ)/i)) 4
    rw [←sub_eq_add_neg] at hb
    push_cast at hb
    convert hb using 1
    ring
  have hl : 0 < log z := log_pos (by exact_mod_cast (show 1<z by omega))
  have h₃ : 1/(3*log z) ≤ unitsProd T := by
    apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ)≠0)
    · unfold unitsProd
      refine prod_nonneg ?_
      intro i hi
      have h : (16:ℝ)< i := by exact_mod_cast (mem_filter.mp hi).2
      rw [sub_nonneg,div_le_iff₀ (by linarith : (0:ℝ)< i)]
      linarith
    refine le_trans ?_ h₂
    rw [div_pow,one_pow,mul_pow]
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_right (by norm_num : (27:ℝ)≤3^4) (by positivity))
  have hs := small_units (A:=A.filter fun i => ¬ 16 < i)
    (fun i hi => hA i (mem_filter.mp hi).1) (fun i hi => le_of_not_gt (mem_filter.mp hi).2)
  have hu := mul_le_mul h₃ hs (by norm_num) (le_trans (by positivity) h₃)
  unfold T unitsProd at hu
  rw [prod_filter_mul_prod_filter_not] at hu
  refine le_trans (le_of_eq ?_) hu
  field_simp
  ring

lemma large_units {A : Finset ℕ} {z : ℕ} (hz : 16 ≤ z) (ha : 2*A.card ≤ z)
    (hh : ∀ p ∈ A, z < p) : 1/2 ≤ unitsProd A := by
  have h : (16:ℝ) ≤ z := by exact_mod_cast hz
  have hh' : (1:ℝ)/z ≤ 1 := (div_le_iff₀ (by linarith : 0 < (z:ℝ))).mpr (by linarith)
  have hb := one_add_mul_le_pow (by linarith : -2 ≤ -((1:ℝ)/z)) A.card
  rw [←sub_eq_add_neg] at hb
  have hu : (A.card:ℝ)/z ≤ 1/2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith only [show 2*(A.card:ℝ) ≤ z by exact_mod_cast ha]
  have hc : (1:ℝ)/2 ≤ (1-1/(z:ℝ))^A.card := by
    refine le_trans ?_ hb
    rw [mul_neg,←mul_div_assoc,mul_one]
    linarith
  rw [←prod_const] at hc
  exact hc.trans (prod_le_prod₀ (fun _ _ => by linarith) (fun i hi =>
    sub_le_sub_left (one_div_le_one_div_of_le (by linarith) (by exact_mod_cast (hh i hi).le)) _))

theorem product_limit {m : ℕ} (hm : 2200 ≤ m) :
    (m:ℝ) ≤ 36*Real.log ((2*Nat.log 2 m:ℕ):ℝ)*m.totient := by
  let z := 2*Nat.log 2 m
  have hz : 16 ≤ z := by
    have := Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega : 2^8 ≤ m)
    unfold z
    omega
  have hc : m.primeFactors.card ≤ Nat.log 2 m := by
    apply Nat.le_log_of_pow_le (by decide)
    rw [←prod_const]
    exact (prod_le_prod (fun i hi => (Nat.prime_of_mem_primeFactors hi).two_le)).trans
      (Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd m))
  have hf := core_units (A:=m.primeFactors.filter fun i => i ≤ z) hz
    (fun _ hi => Nat.prime_of_mem_primeFactors (mem_filter.mp hi).1)
    (fun _ hi => (mem_filter.mp hi).2)
  have hg := large_units (A:=m.primeFactors.filter fun i => ¬i ≤ z) hz
    (Nat.mul_le_mul_left 2 ((card_filter_le _ _).trans hc))
    (fun _ hi => lt_of_not_ge (mem_filter.mp hi).2)
  have hl : 0 < log z := log_pos (by exact_mod_cast (show 1<z by omega))
  have h := mul_le_mul hf hg (by norm_num) (le_trans (by positivity) hf)
  unfold unitsProd at h
  rw [prod_filter_mul_prod_filter_not] at h
  have ht := Nat.totient_eq_mul_prod_factors m
  rw [←Rat.cast_inj (α:=ℝ)] at ht
  push_cast at ht
  simp only [one_div] at h
  rw [ht]
  change (m:ℝ) ≤ 36*log z*_
  have h' := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (m:ℝ))
  field_simp at h'
  simp only [one_div] at h'
  linarith only [mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg (α:=ℝ) m)]
#print axioms product_limit
end
end GN53.Slots


