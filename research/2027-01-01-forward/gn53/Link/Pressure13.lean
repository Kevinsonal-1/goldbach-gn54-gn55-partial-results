import Prime13
import Harmonic13
namespace GN53.Sweep
open Real Finset Filter GN53.Packets GN53.Packets.Chen GN53.Packets.Slice
open GN53.Packets.Slice.Front GN53.ChenGrid Barycenter.BV
open Barycenter.BV.Dynamic.Cut (full)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

def diff (k n z a : ℕ) := flow k n a - (main k n z/4)*(1/(a:ℝ))

lemma start {k n z t w : ℕ} {X Y : Data} {a b c L : ℝ} {T : Finset ℕ}
    (h : Inputs k n X Y z t w a b c L T) :
    9698/10000*mass0 X z≤L*(sift k n).card := by
  have hx := full h.startX h.ha h.xlevel
  have h₀ := remain_mono X h.startX.ready (show z.primesLE⊆z.primesLE∪T from subset_union_left) 1
  linarith only [hx,h₀,h.errX,h.initial]

theorem imbalance :
    ∀ᶠ k : ℕ in atTop, ∀ n z : ℕ, 2^k≤n → n<2*2^k → Even n →
    (∀ l : ℕ,l≤z ↔ l^8<n) → ¬target k n →
    0 < main k n z ∧ 55/1000*main k n z < ∑ a∈cof n,diff k n z a := by
  obtain ⟨w,hh⟩ := assembled_inputs
  obtain ⟨j,hj⟩ := eventually_atTop.mp harmonic_budget
  filter_upwards [hh,comparison_complete,eventually_ge_atTop (10000000000:ℕ),
    eventually_ge_atTop j] with k h hc hk hj' n z hn hu he cut hf
  have hn' : 1≤n := (show 0<2^k by positivity).trans_le hn
  obtain ⟨t,ct⟩ := sixth hn'
  have hx := h n z t hn hu he cut ct (hc n z t hn hu he cut ct)
  obtain ⟨h₀,h₁,_⟩ := factors hk hn hu he cut
  have hl := (logs hk hn hu).1
  have hp : 0 < main k n z := by
    have hd := (size_nat hk hn hu).1
    have hh' : 0<(len k:ℝ)*log n := by positivity
    exact pos_of_mul_pos_right (hh'.trans_le h₁) (by positivity)
  have h₂ := count_sift hk hn hu h₀ h₁ (start hx) hf
  have h₃ := hj n (hj'.trans ((Nat.lt_two_pow_self (n:=k)).le.trans hn)) (cof n)
    (fun _ ha => (mem_filter.mp ha).2)
  unfold harmonic at h₃
  refine ⟨hp,?_⟩
  unfold diff
  rw [sum_sub_distrib,←mul_sum]
  linarith only [h₂,mul_le_mul_of_nonneg_left h₃ h₀]

#print axioms start
#print axioms imbalance
end
end GN53.Sweep
