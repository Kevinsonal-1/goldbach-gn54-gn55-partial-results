import Switch
namespace GN53.Packets.Chen
open Finset
noncomputable section
set_option maxHeartbeats 1300000

def magnify (k : ℕ) := 2^(2*k/5)

lemma room {k : ℕ} (hk : 2200 ≤ k) :
    7*(k+1)^2*(magnify k*(2*k*limit k)) < len k := by
  let a := k/128
  let b := k/15+1
  have hg : ∀ j ≥ 17, 256*j ≤ (2:ℕ)^j := by
    intro j hj
    induction j,hj using Nat.le_induction with
    | base => decide
    | succ j hj ih => rw [pow_succ]; omega
  have h₁ : k+2 ≤ 2^a := by
    have := hg a (by unfold a; omega)
    unfold a at *
    omega
  have h₂ : (3:ℕ)^(k/3-2) ≤ 2^(8*b) := by
    refine (Nat.pow_le_pow_right (by decide : 0 < 3)
      (by unfold b; omega : k/3-2 ≤ 5*b)).trans ?_
    rw [pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have hm : 7*(k+1)^2*(magnify k*(2*k*limit k)) + 1 ≤
      15*(k+2)^4*magnify k*3^(k/3-2) := by
    have h₃ : (k+1)^2*k^2 ≤ (k+2)^4 := by
      rw [show (k+2)^4=(k+2)^2*(k+2)^2 by ring]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left (by omega) _)
    have h₄ := Nat.mul_le_mul_right (magnify k*3^(k/3-2)) h₃
    have h₅ : 0 < (k+2)^4*magnify k*3^(k/3-2) := by unfold magnify; positivity
    unfold limit
    linarith only [h₄,h₅]
  have hs := step_bounds k
  apply Nat.lt_of_succ_le
  apply (Nat.le_div_iff_mul_le (by omega : 0 < 32*step k)).mpr
  calc
    _ ≤ (15*(k+2)^4*magnify k*3^(k/3-2))*(32*(k+2)) :=
      Nat.mul_le_mul hm (Nat.mul_le_mul_left _ hs.2)
    _ = 480*(k+2)^5*magnify k*3^(k/3-2) := by ring
    _ ≤ 2^9*(2^a)^5*magnify k*2^(8*b) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (by decide : (480:ℕ) ≤ 2^9) (Nat.pow_le_pow_left h₁ _))) h₂
    _ ≤ 2^k := by
      unfold magnify
      rw [←pow_mul,←pow_add,←pow_add,←pow_add]
      exact Nat.pow_le_pow_right (by decide) (by unfold a b; omega)
    _ ≤ XL k := by unfold XL; omega

/-- This is an unproved sign condition on a specified finite sum. -/
def Saving (k n : ℕ) : Prop :=
  (magnify k:ℤ) * bias k n ≤ ((magnify k:ℤ)-1)*(keep k n).card

theorem small_saving {k n : ℕ} (hk : 2200 ≤ k) (hn : 2^k ≤ n)
    (hb : Budget k n) (hs : Saving k n) : target k n := by
  by_contra hf
  have hh : magnify k*(2*k*limit k) < (keep k n).card := by
    by_contra! h
    exact (room hk).not_ge ((supply hb).trans (Nat.mul_le_mul_left _ h))
  have hi : (magnify k:ℤ)*(2*k*limit k) < (keep k n).card := by exact_mod_cast hh
  have ho := mul_le_mul_of_nonneg_left (parity_obstruction hk hn hf)
    (Int.natCast_nonneg (magnify k))
  unfold Saving at hs
  linarith only [ho,hs,hi]

theorem reduction (K : ℕ) (hK : 2200 ≤ K)
    (initial : ∀ k ≥ 20, k < K → ∀ n, 2^k ≤ n → n < 2*2^k → Even n → target k n)
    (sieve : ∀ k ≥ K, ∀ n, 2^k ≤ n → n < 2*2^k → Even n → Budget k n)
    (sign : ∀ k ≥ K, ∀ n, 2^k ≤ n → n < 2*2^k → Even n → Saving k n) : (by
  classical
  exact
    ∀ k : ℕ, 20 ≤ k →
      let N : ℕ := 2 ^ k
      ∀ n : ℕ, N ≤ n → n < 2*N → Even n →
        let d := k/3
        ∃ p : ℕ → ℕ, (∀ i < d, 5 ≤ p i ∧ p i < N/2 ∧ Nat.Prime (p i) ∧ Nat.Prime (n-p i)) ∧
          let C := fun f : ℕ → ℕ => (∑ i ∈ Finset.range d,
            if f i = 0 then 0 else if f i = 1 then p i else n-p i) % n
          ∀ f g : ℕ → ℕ, (∀ i < d, f i < 3 ∧ g i < 3) → (∃ i < d, f i ≠ g i) →
            k ≤ Nat.dist (C f) (C g) ∧ Nat.dist (C f) (C g) + k ≤ n) := by
  intro k hk N n hn hu he
  by_cases hs : k < K
  · exact initial k hk hs n hn hu he
  exact small_saving (hK.trans (le_of_not_gt hs)) hn
    (sieve k (le_of_not_gt hs) n hn hu he) (sign k (le_of_not_gt hs) n hn hu he)

#print axioms room
#print axioms small_saving
#print axioms reduction
end
end GN53.Packets.Chen
