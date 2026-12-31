import RawTwo
import FailedRows
import Mesh
/- Uses GN53.ChenGrid.raw_bound from the Chen line and
   GN53.Packets.Slice.Front.last_sum from the main line.
   External ANT is imported transitively. -/
namespace GN53.Slots
open Packets Packets.Chen Packets.Slice.Front GN53.ChenGrid Filter
open scoped Topology

theorem two_population :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, 2^k ≤ n → n < 2*2^k → Even n →
      len k ≤ 128000*(k+1)^2*(keep k n).card := by
  filter_upwards [last_sum,raw_bound] with k hs hb n hn hu he
  exact (hs n hn hu he ((hb n hn hu).trans (by norm_num))).1

theorem pointwise_optimal_two :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, 2^k ≤ n → n < 2*2^k → Even n →
      Achieved k n := by
  filter_upwards [raw_two,raw_bound] with k hs hb n hn hu he
  exact hs n hn hu he ((hb n hn hu).trans (by norm_num))

theorem optimal_two_rate {n : ℕ → ℕ} (h : ∀ᶠ k : ℕ in atTop,
    2^k ≤ n k ∧ n k < 2*2^k ∧ Even (n k)) :
    Tendsto (fun k => (twoMax k (n k):ℝ)/k) atTop (𝓝 (Real.logb 3 2)) := by
  apply achieved_rate
  filter_upwards [h,pointwise_optimal_two] with k hs hh
  obtain ⟨hn,hu,he⟩ := hs
  exact ⟨hn,hu,hh (n k) hn hu he⟩

theorem failure_products :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, 2^k ≤ n → n < 2*2^k → Even n → ¬ GN53.target k n →
      2*(exacts k n).card < (keep k n).card ∧
      (keep k n).card < 2*(products k n).card ∧
      Unified k (boosted 4000 k) (modulus k) (products k n) := by
  filter_upwards [two_population,high_enough 4000,eventually_ge_atTop (2200:ℕ)]
    with k h hh hk n hn hu he hf
  exact products_on_failure hk hn hf hh (h n hn hu he)

#print axioms two_population
#print axioms pointwise_optimal_two
#print axioms optimal_two_rate
#print axioms failure_products
end GN53.Slots
