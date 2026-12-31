import Strong
import Pointwise
namespace GN53.Slots
open Filter

theorem strong_three :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, 2^k ≤ n → n < 2*2^k → Even n →
      AlmostPrime k n (slots k) (Centered k) := by
  filter_upwards [transfer_three,eventually_ge_atTop (2200:ℕ)] with k h hk n hn hu he
  exact h n hn hu he _ _ (strong_selects hk)

#print axioms strong_three
end GN53.Slots
