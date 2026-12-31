import Capacity
import StrongDouble
namespace GN53.Slots
open Finset Filter
open scoped Classical Topology
noncomputable section

def doubleRule (k n : ℕ) : Rule := fun d p =>
  ∀ i < d, 5 ≤ p i ∧ p i < 2^k/2 ∧ Nat.Prime (p i) ∧ Nat.Prime (n-p i)

def doubleMax (k n : ℕ) := capacity k n (doubleRule k n)
def rare (k : ℕ) := (Ico (2^k) (2*2^k)).filter fun n =>
  Even n ∧ doubleMax k n < slots k

lemma actual_double {k n : ℕ} (hk : 2200 ≤ k) (hn : 2^k ≤ n) (hu : n < 2*2^k)
    (he : Even n) (hx : n ∉ misses k (slots k) (Centered k)) :
    slots k ≤ doubleMax k n ∧ feasible k n (doubleRule k n) (doubleMax k n) ∧
    (∀ d, feasible k n (doubleRule k n) d → d ≤ doubleMax k n) ∧
    k * 3^(doubleMax k n) ≤ n := by
  have h : DoublePrime k n (slots k) (Centered k) := by
    by_contra hh
    exact hx (mem_filter.mpr ⟨mem_Ico.mpr ⟨hn,hu⟩,he,hh⟩)
  obtain ⟨p,hp,_,hg⟩ := h
  apply is_max hk hn hu
  refine ⟨p,?_,hg n hn⟩
  intro i hi
  obtain ⟨hl,hb,_,_,hx',hy⟩ := hp i hi
  exact ⟨hl,hb,hx',hy⟩

theorem rare_bound (e : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ, 2200 ≤ K ∧ ∀ k ≥ K,
      ((rare k).card:ℝ) * ((k:ℝ)+1)^e ≤ C * (2:ℝ)^k := by
  obtain ⟨C,hC,K,hK,h⟩ := strong_double e
  refine ⟨C,hC,K,hK,?_⟩
  intro k hk
  have hs : rare k ⊆ misses k (slots k) (Centered k) := by
    intro n hn
    obtain ⟨hi,he,hlt⟩ := mem_filter.mp hn
    obtain ⟨hl,hu⟩ := mem_Ico.mp hi
    by_contra hx
    exact hlt.not_ge (actual_double (hK.trans hk) hl hu he hx).1
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hs))
    (by positivity)).trans (h k hk)

theorem double_rate {n : ℕ → ℕ}
    (h : ∀ᶠ k : ℕ in atTop, 2^k ≤ n k ∧ n k < 2*2^k ∧ Even (n k) ∧
      n k ∉ misses k (slots k) (Centered k)) :
    Tendsto (fun k => (doubleMax k (n k):ℝ)/k) atTop (𝓝 (Real.logb 3 2)) := by
  apply optimal_rate
  filter_upwards [h,eventually_ge_atTop (2200:ℕ)] with k hs hk
  obtain ⟨hn,hu,he,hx⟩ := hs
  obtain ⟨hl,⟨p,_,hg⟩,_⟩ := actual_double hk hn hu he hx
  exact ⟨hl,n k,p,hn,hu,hg⟩
#print axioms actual_double
#print axioms rare_bound
#print axioms double_rate
end
end GN53.Slots
