import Spike13
namespace GN53.Sweep
open Real Finset Filter GN53.Packets GN53.Packets.Slice.Front GN53.ChenGrid
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {k n z a b : ℕ}

theorem forced_band :
    ∀ᶠ k : ℕ in atTop, ∀ n z : ℕ, 2^k≤n → n<2*2^k → Even n →
    (∀ l : ℕ,l≤z ↔ l^8<n) → ¬target k n →
    0 < main k n z ∧
    ∃ c∈bins, main k n z/800 < ∑ a∈hot k n z c,liftF k n z a ∧
      1 < 2401*log n*harmonic (hot k n z c) ∧
      (z:ℝ) < 2401*log n*(hot k n z c).card := by
  obtain ⟨j,hj⟩ := eventually_atTop.mp harmonic_budget
  filter_upwards [imbalance,cap,eventually_ge_atTop (10000000000:ℕ),
    eventually_ge_atTop j] with k h hc hk hj' n z hn hu he cut hf
  obtain ⟨hm,hs⟩ := h n z hn hu he cut hf
  have ht := hj n (hj'.trans ((Nat.lt_two_pow_self (n:=k)).le.trans hn)) (cof n)
    (fun _ ha => (mem_filter.mp ha).2)
  have hl := (logs hk hn hu).1
  obtain ⟨hd,hz⟩ := split_mass hk hn hu he cut hm
  have hh : 18/1000*main k n z < ∑ a∈cof n,liftF k n z a := by
    unfold harmonic at ht
    unfold liftF
    unfold diff at hs
    rw [sum_sub_distrib,←mul_sum] at hs ⊢
    linarith only [hm,hs,mul_le_mul_of_nonneg_left ht hm.le]
  obtain ⟨c,h₁,h₂⟩ := locate hl hm hh
  exact ⟨hm,c,h₁,h₂,spread hl hz hm cut hd (hc n hn hu) h₂⟩

#print axioms forced_band
end
end GN53.Sweep
