import Admissible
import Wheel
namespace GN53.Slots
open Finset
noncomputable section
set_option maxHeartbeats 1600000

lemma local_nonneg (n : ℕ) {p : ℕ} (hp : Nat.Prime p) : 0 ≤ localRate n p := by
  unfold localRate
  split
  · exact zero_le_one
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  rw [sub_nonneg,div_le_iff₀ (by linarith : (0:ℝ)<p-1)]
  linarith

lemma local_le (n : ℕ) {p : ℕ} (hp : Nat.Prime p) (hd : ¬ p ∣ n) :
    localRate n p ≤ 1-1/(p:ℝ) := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  rw [localRate,ite_eq_right hd]
  exact sub_le_sub_left (one_div_le_one_div_of_le (by linarith) (by linarith)) _

lemma phi_real (m : ℕ) :
    (m.totient:ℝ) = (m:ℝ)*∏ p ∈ m.primeFactors, (1-1/(p:ℝ)) := by
  have h := Nat.totient_eq_mul_prod_factors m
  rw [←Rat.cast_inj (α:=ℝ)] at h
  push_cast at h
  simpa only [one_div] using h

lemma collision_gain {n m : ℕ} (hm : 0 < m) :
    localGain n m.primeFactors * (n.gcd m).totient * m ≤
      (m.totient:ℝ)*(n.gcd m) := by
  have hp := Nat.gcd_pos_of_pos_right n hm
  have he : (n.gcd m).primeFactors = m.primeFactors.filter (fun p => p ∣ n) := by
    ext p
    simp only [Nat.mem_primeFactors,mem_filter,Nat.dvd_gcd_iff]
    grind
  have hprod : localGain n m.primeFactors *
      (∏ p ∈ (n.gcd m).primeFactors, (1-1/(p:ℝ))) ≤
      ∏ p ∈ m.primeFactors, (1-1/(p:ℝ)) := by
    rw [he,prod_filter,localGain,←prod_mul_distrib]
    refine prod_le_prod₀ ?_ ?_
    · intro i hi
      have hi' := Nat.prime_of_mem_primeFactors hi
      apply mul_nonneg (local_nonneg n hi')
      split
      · have h : (2:ℝ) ≤ i := by exact_mod_cast hi'.two_le
        rw [sub_nonneg,div_le_iff₀ (by linarith : 0 < (i:ℝ))]
        linarith
      · exact zero_le_one
    · intro i hi
      split
      · rename_i hd
        simp [localRate,hd]
      · rename_i hd
        rw [mul_one]
        exact local_le n (Nat.prime_of_mem_primeFactors hi) hd
  rw [phi_real,phi_real m]
  linarith only [mul_le_mul_of_nonneg_left hprod (by positivity : (0:ℝ) ≤ (m:ℝ)*(n.gcd m))]

theorem collision_count {k : ℕ} (hk : 2200 ≤ k) (n : ℕ) :
    height k^2 * (admiss n (modulus k)).card * (n.gcd (modulus k)).totient ≤
      16*k*(n.gcd (modulus k)) := by
  let m := modulus k
  obtain ⟨hm,_,hc⟩ := sparse_units hk
  have h0 : 0 < m := by unfold m; omega
  have he : (height k:ℝ)^2 * (m.totient:ℝ)^2 ≤ 16*(k:ℝ)^2 := by
    rw [←mul_pow]
    have hj := Nat.pow_le_pow_left hc 2
    rw [mul_pow 4] at hj
    exact_mod_cast hj
  have hg := collision_gain (n:=n) h0
  have ht := mul_le_mul_of_nonneg_left hg
    (by positivity : (0:ℝ) ≤ (height k:ℝ)^2*m.totient)
  have hu := mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) (n.gcd m))
  have hz : (k:ℝ) ≤ m := by exact_mod_cast hm.le
  have hv := mul_le_mul_of_nonneg_left hz
    (by positivity : (0:ℝ) ≤ 16*(k:ℝ)*(n.gcd m))
  have hr : (height k:ℝ)^2*(admiss n m).card*(n.gcd m).totient ≤
      16*(k:ℝ)*(n.gcd m) := by
    rw [admiss_eq]
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < m)
    linarith only [ht,hu,hv]
  exact_mod_cast hr
#print axioms collision_count
end
end GN53.Slots

