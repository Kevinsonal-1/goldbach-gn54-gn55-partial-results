import Mangoldt12
namespace GN53.Arc
open Finset Real
open scoped Classical
noncomputable section

def bill (k n : ℕ) : ℝ := ((ceiling k:ℝ)+4*√(n:ℝ))*(log n)^2

theorem deficit {k n : ℕ} (hk : 186≤k) (hn : 2^k≤n) (ht : ¬target k n) :
    convolution k n ≤ bill k n := by
  refine (bridge_sum hn).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  exact add_le_add (by exact_mod_cast global_scarcity hk hn ht) le_rfl

/-- Conditional interface. Neither the finite segment nor the pointwise analytic input
    is assumed elsewhere or discharged here. -/
theorem reduction (K : ℕ) (hK : 186≤K)
    (initial : ∀ k ≥ 20, k < K → ∀ n, 2^k ≤ n → n < 2*2^k → Even n → target k n)
    (lower : ∀ k ≥ K, ∀ n, 2^k ≤ n → n < 2*2^k → Even n →
      bill k n < convolution k n) : (by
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
  by_cases h : k<K
  · exact initial k hk h n hn hu he
  by_contra ht
  exact (lower k (by omega) n hn hu he).not_ge (deficit (by omega) hn ht)

#print axioms deficit
#print axioms reduction
end
end GN53.Arc
