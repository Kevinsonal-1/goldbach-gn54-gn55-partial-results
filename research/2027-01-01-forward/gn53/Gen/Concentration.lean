import Grid
import Depth
namespace GN53.Slots.Variance
open Finset Packets
set_option maxHeartbeats 1500000

theorem concentrated {k n d q : ℕ} {p : ℕ → ℕ} (hk : 2200 ≤ k)
    (hg : Gap k n d p) (hp : ∀ i < d, p i ≤ n) (hq : 0 < q) (hq' : q^2 ≤ k)
    (a : ℕ → ℤ)
    (hc : ∑ i ∈ range d, ((q:ℤ)*p i-n*a i)^2 ≤ 31*(k:ℤ)*(len k)^2) :
    (3:ℝ)/2*Real.logb 3 k ≤ (k:ℝ)*Real.logb 3 2 - d := by
  obtain ⟨hl,hu,_⟩ := sizes hk
  have hd := rational_grid hg hp (by omega) hq a
  have h : (k*3^d)^2 ≤ (q*k)^2 + 8*(31*k*(len k)^2) := by
    have h' := hd.trans (add_le_add_right (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℤ)≤8)) _)
    exact_mod_cast h'
  have hl' : k^2 ≤ (len k)^2 := Nat.pow_le_pow_left (by omega) _
  have huv : 16*k*len k ≤ 2^k :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ k))).trans hu
  have ht : k^3*(3^d)^2 ≤ (2^k)^2 := by
    have h1 := Nat.mul_le_mul_left k h
    have h2 := Nat.mul_le_mul_right (k^3) hq'
    have h3 := Nat.mul_le_mul_left (k^2) hl'
    linarith only [h1,h2,h3,Nat.pow_le_pow_left huv 2,show 0 ≤ k^2*(len k)^2 by positivity]
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hr : (k:ℝ)^3 * (3^d)^2 ≤ (2^k)^2 := by exact_mod_cast ht
  have hh := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 3) (by positivity) hr
  rw [Real.logb_mul (by positivity) (by positivity)] at hh
  simp only [Real.logb_pow,Real.logb_self_eq_one (by norm_num : (1:ℝ)<3),
    Nat.cast_ofNat,mul_one] at hh
  linarith only [hh]

theorem fixed_band_cost {k n d : ℕ} {p : ℕ → ℕ} (hk : 2200 ≤ k) (hn : 2^k ≤ n)
    (hd : d ≤ k) (hg : Gap k n d p) (hb : ∀ i < d, p i ≤ 5*len k+1) :
    (3:ℝ)/2*Real.logb 3 k ≤ (k:ℝ)*Real.logb 3 2 - d := by
  obtain ⟨hl,hu,_⟩ := sizes hk
  have hp : ∀ i < d, p i ≤ n := by
    intro i hi
    have := Nat.mul_le_mul_right (len k) (show 16 ≤ 16*(k+1) by omega)
    have := hb i hi
    omega
  apply concentrated hk hg hp (by decide : 0 < 1) (by omega) (fun _ => 0)
  simp only [Nat.cast_one,mul_zero,one_mul,sub_zero]
  have hs : (∑ i ∈ range d, (p i)^2) ≤ 31*k*(len k)^2 := by
    have he : (5*len k+1)^2 ≤ 31*(len k)^2 := by nlinarith
    refine (sum_le_sum (g:=fun _ => 31*(len k)^2)
      (fun i hi => (Nat.pow_le_pow_left (hb i (mem_range.mp hi)) _).trans he)).trans ?_
    simp only [sum_const,card_range,smul_eq_mul]
    linarith only [Nat.mul_le_mul_right (31*(len k)^2) hd]
  exact_mod_cast hs

#print axioms concentrated
#print axioms fixed_band_cost
end GN53.Slots.Variance
