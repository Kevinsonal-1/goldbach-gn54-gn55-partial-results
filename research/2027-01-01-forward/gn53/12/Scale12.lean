import Global12
namespace GN53.Arc
open Finset
set_option maxHeartbeats 2200000

def ceiling (k : ℕ) := 194*k^3*3^(k/3-2)

lemma high {k : ℕ} (hk : 20≤k) : 32*k^2 ≤ 2^k := by
  induction k,hk using Nat.le_induction with
  | base => decide
  | succ k h ih =>
    rw [pow_succ 2 k]
    nlinarith

lemma thin {t : ℕ} (ht : 60≤t) : 2^28*(4*t)^5 ≤ 3^t := by
  induction t,ht using Nat.le_induction with
  | base => decide
  | succ t h ih =>
    have hh := Nat.pow_le_pow_left (show 10*(4*(t+1)) ≤ 11*(4*t) by omega) 5
    rw [pow_succ 3 t]
    linarith only [ih,hh,Nat.zero_le (3^t)]

lemma compressed {k : ℕ} (hk : 186≤k) : bound k (32*k^2) ≤ ceiling k := by
  have h₁ : k ≤ 4*(k/3-2) := by omega
  have h₂ := (Nat.mul_le_mul_left (2^28) (Nat.pow_le_pow_left h₁ 5)).trans (thin (by omega))
  have h₃ : 1 ≤ k^2 := Nat.one_le_pow _ _ (by omega)
  have h₄ : 1 ≤ k^4 := Nat.one_le_pow _ _ (by omega)
  have h₅ := Nat.mul_le_mul
    (Nat.pow_le_pow_left (show 4*(32*k^2)+1 ≤ 129*k^2 by omega) 2)
    (show 8*(32*k^2)^2+1 ≤ 8193*k^4 by linarith only [h₄])
  have h₆ : 3*k*(2*(32*k^2)+1) ≤ 193*k^3 := by
    have h₇ : 3≤k^2 := (by decide : 3≤186^2).trans (Nat.pow_le_pow_left hk _)
    linarith only [Nat.mul_le_mul_right k h₇]
  unfold bound ceiling
  linarith only [Nat.mul_le_mul_right (3^(k/3-2)) h₆,Nat.mul_le_mul_left (k^3) h₂,h₅,
    Nat.zero_le (k^8)]

theorem scarcity {k n : ℕ} (hk : 20≤k) (hn : 2^k≤n) (ht : ¬target k n) :
    (pairs k n).card ≤ bound k (32*k^2) := by
  have hp : 0<32*k^2 := by positivity
  have h₀ := (high hk).trans hn
  let H := n/(32*k^2)+1
  have h₁ : n≤32*k^2*H := (Nat.lt_mul_div_succ _ hp).le
  have h₂ : 16*k^2*H≤n := by
    unfold H
    linarith only [Nat.mul_div_le n (32*k^2),h₀]
  exact all_windows hk hn (Nat.succ_pos _) h₂ h₁ ht

theorem global_scarcity {k n : ℕ} (hk : 186≤k) (hn : 2^k≤n) (ht : ¬target k n) :
    (pairs k n).card ≤ ceiling k :=
  (scarcity (by omega) hn ht).trans (compressed hk)

#print axioms thin
#print axioms compressed
#print axioms scarcity
#print axioms global_scarcity
end GN53.Arc
