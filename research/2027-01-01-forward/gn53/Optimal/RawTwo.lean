import Product11
import RatioTwo
namespace GN53.Slots
open Packets Packets.Chen Packets.Slice.Front GN53.ChenMean Filter
open scoped Topology

def Achieved (k n : ℕ) : Prop :=
  Retained k n (boosted 4000 k) ∧ boosted 4000 k ≤ twoMax k n ∧
  feasible k n (twoRule k n) (twoMax k n) ∧
  (∀ d, feasible k n (twoRule k n) d → d ≤ twoMax k n) ∧
  k * 3^(twoMax k n) ≤ n

theorem raw_two :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, 2^k ≤ n → n < 2*2^k → Even n →
      raw k n ≤ 6558/10000 → Achieved k n := by
  filter_upwards [last_sum,high_enough 4000,eventually_ge_atTop (2200:ℕ)]
    with k h hh hk n hn hu he hr
  have hc := retained_bonus hk hh (h n hn hu he hr).1
  exact ⟨hc,two_capacity hk hn hu hc⟩

theorem achieved_rate {n : ℕ → ℕ} (h : ∀ᶠ k : ℕ in atTop,
    2^k ≤ n k ∧ n k < 2*2^k ∧ Achieved k (n k)) :
    Tendsto (fun k => (twoMax k (n k):ℝ)/k) atTop (𝓝 (Real.logb 3 2)) := by
  apply optimal_rate
  filter_upwards [h] with k hs
  obtain ⟨hn,hu,_,hl,⟨p,_,hg⟩,_⟩ := hs
  exact ⟨(Nat.le_add_right _ _).trans hl,n k,p,hn,hu,hg⟩

theorem raw_rate {n : ℕ → ℕ} (h : ∀ᶠ k : ℕ in atTop,
    2^k ≤ n k ∧ n k < 2*2^k ∧ Even (n k) ∧ raw k (n k) ≤ 6558/10000) :
    Tendsto (fun k => (twoMax k (n k):ℝ)/k) atTop (𝓝 (Real.logb 3 2)) := by
  apply achieved_rate
  filter_upwards [h,raw_two] with k hs hh
  obtain ⟨hn,hu,he,hr⟩ := hs
  exact ⟨hn,hu,hh (n k) hn hu he hr⟩

#print axioms raw_two
#print axioms raw_rate
end GN53.Slots
