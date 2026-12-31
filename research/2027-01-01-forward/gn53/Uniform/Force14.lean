import Keep14
import Slim14
import Bands13
namespace GN53.Narrow
open Real Finset Filter GN53.Packets GN53.Packets.Chen GN53.Packets.Slice GN53.Packets.Slice.Front GN53.ChenGrid
open Barycenter.BV
open Barycenter.BV.Dynamic.Cut (depth)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
variable {k n z a b i : ℕ}

def bins := (Icc 1 5) ×ˢ (univ : Finset Bool)
def group (n : ℕ) (c : ℕ × Bool) := (core n).filter fun a => Sweep.label n a=c
def excess (k n z a : ℕ) := keepFlow k n a - 26/100*main k n z*(1/(a:ℝ))

lemma detect (hl : 0<log n) (hm : 0 < main k n z)
    (hs : 34/10000*main k n z < ∑ a∈core n,excess k n z a) :
    ∃ c∈bins, main k n z/3000 < ∑ a∈group n c,excess k n z a := by
  have h (x : ℕ) (hx : x∈core n) : Sweep.label n x ∈ bins := by
    obtain ⟨hx',h₁⟩ := mem_filter.mp hx
    have h₀ := Sweep.lower_index hl (mem_filter.mp hx').2.pos.le (Sweep.root_lower hx')
    exact mem_product.mpr ⟨mem_Icc.mpr (by unfold Sweep.label;dsimp;omega),mem_univ _⟩
  rw [←sum_fiberwise_of_maps_to h] at hs
  by_contra! hf
  have he : bins.card=10 := by simp [bins,Nat.card_Icc]
  unfold group at hf
  have hi := hs.trans_le (sum_le_sum hf)
  rw [sum_const,he,nsmul_eq_mul] at hi
  norm_num at hi
  linarith

theorem small_total :
    ∀ᶠ k : ℕ in atTop, ∀ n z : ℕ, 2^k≤n → n<2*2^k → Even n →
    (∀ l : ℕ,l≤z ↔ l^8<n) →
    ∑ a∈Sweep.cof n,∑ b∈lowPart k n a,log b ≤ 1891/10000*main k n z := by
  obtain ⟨w,hh⟩ := assembled_inputs
  obtain ⟨j,hj⟩ := eventually_atTop.mp density
  filter_upwards [hh,comparison_complete,eventually_ge_atTop (10000000000:ℕ),
    eventually_ge_atTop j] with k h hc hk hj' n z hn hu he cut
  have hn' : 1≤n := (show 0<2^k by positivity).trans_le hn
  obtain ⟨t,ct⟩ := sixth hn'
  have hx := h n z t hn hu he cut ct (hc n z t hn hu he cut ct)
  have hd := hj n (hj'.trans ((Nat.lt_two_pow_self (n:=k)).le.trans hn))
  exact (sweep_small (by omega) hu).trans (bill hk hn hu cut hd hx)

theorem forced_core :
    ∀ᶠ k : ℕ in atTop, ∀ n z : ℕ, 2^k≤n → n<2*2^k → Even n →
    (∀ l : ℕ,l≤z ↔ l^8<n) → ¬target k n →
    0 < main k n z ∧
    7759/10000*main k n z < ∑ a∈core n,keepFlow k n a ∧
    34/10000*main k n z < ∑ a∈core n,excess k n z a ∧
    ∃ c∈bins, main k n z/3000 < ∑ a∈group n c,excess k n z a := by
  obtain ⟨w,hh⟩ := assembled_inputs
  obtain ⟨j,hj⟩ := eventually_atTop.mp harmonic_budget
  obtain ⟨j',hj'⟩ := eventually_atTop.mp density
  filter_upwards [hh,comparison_complete,eventually_ge_atTop (10000000000:ℕ),
    eventually_ge_atTop j,eventually_ge_atTop j'] with k h hc hk h₃ h₄ n z hn hu he cut hf
  have hn' : 1≤n := (show 0<2^k by positivity).trans_le hn
  obtain ⟨t,ct⟩ := sixth hn'
  have hx := h n z t hn hu he cut ct (hc n z t hn hu he cut ct)
  obtain ⟨h₀,h₁,_⟩ := factors hk hn hu he cut
  have hl := (logs hk hn hu).1
  have hp : 0 < main k n z := by
    have hd := (size_nat hk hn hu).1
    have hh' : 0<(len k:ℝ)*log n := by positivity
    exact pos_of_mul_pos_right (hh'.trans_le h₁) (by positivity)
  have h₂ := Sweep.count_sift hk hn hu h₀ h₁ (Sweep.start hx) hf
  have hkn := (Nat.lt_two_pow_self (n:=k)).le.trans hn
  have hb := bill hk hn hu cut (hj' n (h₄.trans hkn)) hx
  have ht := keep_sum (by omega : 2200≤k) hu hl
  have hw := hj n (h₃.trans hkn) (core n) (by
    intro x hx'
    obtain ⟨ho,hi⟩ := mem_filter.mp hx'
    have h' := (mem_filter.mp ho).2
    exact ⟨h'.pos,h'.top,h'.sq,hi.le,h'.rough⟩)
  have hv : 7759/10000*main k n z < ∑ a∈core n,keepFlow k n a := by
    linarith only [ht,h₂,hb]
  have hu' : 34/10000*main k n z < ∑ a∈core n,excess k n z a := by
    unfold Sweep.harmonic at hw
    unfold excess
    rw [sum_sub_distrib,←mul_sum]
    linarith only [hv,hp,mul_le_mul_of_nonneg_left hw h₀]
  exact ⟨hp,hv,hu',detect hl hp hu'⟩

#print axioms detect
#print axioms small_total
#print axioms forced_core
end
end GN53.Narrow
