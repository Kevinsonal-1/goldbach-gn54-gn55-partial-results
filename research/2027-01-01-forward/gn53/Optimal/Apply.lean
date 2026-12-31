import Mesh
import Product11
open Finset Real Filter GN53.Packets GN53.Packets.Chen GN53.Packets.Slice.Front
open scoped Classical
noncomputable section
namespace GN53.ChenGrid
set_option maxHeartbeats 1800000

theorem comparison_complete :
    ∀ᶠ k : ℕ in atTop, ∀ n z t : ℕ, 2^k ≤ n → n < 2*2^k → Even n →
      (∀ l : ℕ, l ≤ z ↔ l^8<n) → (∀ l : ℕ, l ≤ t ↔ l^6<n) → Compare k n z t := by
  filter_upwards [comparison,raw_bound] with k h hb n z t hn hu he hz ht
  exact h n z t hn hu he hz ht ((hb n hn hu).trans (by norm_num))

theorem fixed_window :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, 2^k ≤ n → n < 2*2^k → Even n →
      len k ≤ 128000*(k+1)^2*(keep k n).card ∧
      (GN53.target k n ∨ Three.Labels.ProductGroup k n) := by
  filter_upwards [last_sum,raw_bound] with k h hb n hn hu he
  exact h n hn hu he ((hb n hn hu).trans (by norm_num))

def mult (k : ℕ) := 2^(9*k/20)

lemma large_room {k : ℕ} (hk : 30000 ≤ k) :
    128000*(k+1)^2*(mult k*(2*k*limit k)) < len k := by
  let a := k/512
  let b := k/15+1
  have hg : ∀ j ≥ 20, 1024*j ≤ (2:ℕ)^j := by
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
  have hm : 128000*(k+1)^2*(mult k*(2*k*limit k)) + 1 ≤
      256001*(k+2)^4*mult k*3^(k/3-2) := by
    have h₃ : (k+1)^2*k^2 ≤ (k+2)^4 := by
      rw [show (k+2)^4=(k+2)^2*(k+2)^2 by ring]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left (by omega) _)
    have h₄ := Nat.mul_le_mul_right (mult k*3^(k/3-2)) h₃
    have h₅ : 0 < (k+2)^4*mult k*3^(k/3-2) := by unfold mult; positivity
    unfold limit
    linarith only [h₄,h₅]
  have hs := step_bounds k
  apply Nat.lt_of_succ_le
  apply (Nat.le_div_iff_mul_le (by omega : 0 < 32*step k)).mpr
  calc
    _ ≤ (256001*(k+2)^4*mult k*3^(k/3-2))*(32*(k+2)) :=
      Nat.mul_le_mul hm (Nat.mul_le_mul_left _ hs.2)
    _ = 8192032*(k+2)^5*mult k*3^(k/3-2) := by ring
    _ ≤ 2^23*(2^a)^5*mult k*2^(8*b) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (by decide : (8192032:ℕ) ≤ 2^23) (Nat.pow_le_pow_left h₁ _))) h₂
    _ ≤ 2^k := by
      unfold mult
      rw [←pow_mul,←pow_add,←pow_add,←pow_add]
      exact Nat.pow_le_pow_right (by decide) (by unfold a b; omega)
    _ ≤ XL k := by unfold XL; omega


theorem obstruction :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, 2^k ≤ n → n < 2*2^k → Even n →
    ¬ GN53.target k n →
    ((mult k:ℤ)-1)*(keep k n).card < (mult k:ℤ)*bias k n := by
  filter_upwards [fixed_window,eventually_ge_atTop (30000:ℕ)] with k h hk n hn hu he hf
  have hh : mult k*(2*k*limit k) < (keep k n).card := by
    by_contra! h'
    exact (large_room hk).not_ge ((h n hn hu he).1.trans (Nat.mul_le_mul_left _ h'))
  have hi : (mult k:ℤ)*(2*k*limit k) < (keep k n).card := by exact_mod_cast hh
  have ho := mul_le_mul_of_nonneg_left (parity_obstruction (by omega) hn hf)
    (Int.natCast_nonneg (mult k))
  linarith only [ho,hi]

#print axioms comparison_complete
#print axioms fixed_window
#print axioms large_room
#print axioms obstruction
end GN53.ChenGrid
