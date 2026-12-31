import Capacity
import StrongThree
namespace GN53.Slots
open Finset Filter
open scoped Classical Topology
noncomputable section

-- Here the maximum allows all P₃ complements, without requiring equal Ω.
def threeRule (k n : ℕ) : Rule := fun d p =>
  ∀ i < d, 5 ≤ p i ∧ p i < 2^k/2 ∧ Nat.Prime (p i) ∧ 1 < n-p i ∧
    (n-p i).primeFactorsList.length ≤ 3

def threeMax (k n : ℕ) := capacity k n (threeRule k n)

theorem actual_three :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, 2^k ≤ n → n < 2*2^k → Even n →
    slots k ≤ threeMax k n ∧ feasible k n (threeRule k n) (threeMax k n) ∧
    (∀ d, feasible k n (threeRule k n) d → d ≤ threeMax k n) ∧
    k * 3^(threeMax k n) ≤ n := by
  filter_upwards [strong_three,eventually_ge_atTop (2200:ℕ)] with k h hk n hn hu he
  obtain ⟨_,_,p,hp,_,hg⟩ := h n hn hu he
  apply is_max hk hn hu
  refine ⟨p,?_,hg n hn⟩
  intro i hi
  obtain ⟨hl,hb,_,_,⟨hx,hy,_,hz⟩,_⟩ := hp i hi
  exact ⟨hl,hb,hx,hy,hz⟩

theorem three_rate {n : ℕ → ℕ}
    (h : ∀ᶠ k : ℕ in atTop, 2^k ≤ n k ∧ n k < 2*2^k ∧ Even (n k)) :
    Tendsto (fun k => (threeMax k (n k):ℝ)/k) atTop (𝓝 (Real.logb 3 2)) := by
  apply optimal_rate
  filter_upwards [h,actual_three] with k hs hh
  obtain ⟨hn,hu,he⟩ := hs
  obtain ⟨hl,⟨p,_,hg⟩,_⟩ := hh (n k) hn hu he
  exact ⟨hl,n k,p,hn,hu,hg⟩
#print axioms actual_three
#print axioms three_rate
end
end GN53.Slots
