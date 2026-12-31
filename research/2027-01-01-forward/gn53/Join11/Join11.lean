import Stage11
import Connect
namespace GN53.Packets.Slice.Front
open Finset Real Filter Barycenter.BV Chen GN53.ChenMean
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000

def Compare (k n z t : ℕ) := mass0 (Ydata k n) t ≤ 492/1000*main k n z

theorem assembled_inputs :
    ∃ w : ℕ, ∀ᶠ k : ℕ in atTop, ∀ n z t : ℕ, 2^k ≤ n → n < 2*2^k → Even n →
      (∀ l : ℕ, l ≤ z ↔ l^8<n) → (∀ l : ℕ, l ≤ t ↔ l^6<n) → Compare k n z t →
      Inputs k n (X k n) (Ydata k n) z t w (sized n 8) (sized n (24/7))
        (sized n 6) (log n) (marked n) := by
  obtain ⟨w,hw⟩ := large
  refine ⟨w,?_⟩
  filter_upwards [hw,original_error,switched_inputs] with k h herr hY n z t hn hu he cut ct comp
  have hk := h.1
  obtain ⟨hl,_,hh,_⟩ := logs hk hn hu
  obtain ⟨hd,htop,_⟩ := size_nat hk hn hu
  obtain ⟨hp,hm,hsq⟩ := factors hk hn hu he cut
  have hx := original_range h hn hu he cut
  obtain ⟨hz,hwz⟩ := z_large h hn hu cut
  have hzt : z ≤ t := (ct z).mpr ((Nat.pow_le_pow_right (by omega) (by decide : 6≤8)).trans_lt
    ((cut _).mp le_rfl))
  have h₀ : 0<t := by omega
  have ht := (ct _).mp le_rfl
  have ht₄ := (Nat.pow_le_pow_right h₀ (by decide : 4≤6)).trans_lt ht
  have htc : (t:ℝ) ≤ sized n 6 := by simpa using sized_upper h₀ (by decide : 0<6) ht
  have hlrg := h
  obtain ⟨_,hw₁,hf,hw₂,_,hw₃⟩ := h
  obtain ⟨hy,hyl,hye,hy₂⟩ := hY n hn hu he t ht₄ (sized n 6)
    (by rw [sized_log];ring) w (by omega) hf hw₂ (by omega) htc
    (by rw [sized_log]; linarith only [hw₃,log_floor hn]) (main k n z) hm
  have h₁ : 0<n := (show 0<2^k by positivity).trans_le hn
  have ha : 1<sized n 8 := one_lt_exp_iff.mpr (by positivity)
  have hg (i : ℕ) (hi : i∈marked n) := bounds h₁ cut hi
  have hv : Barycenter.BV.Valid (X k n) (marked n) := by
    intro i hi
    obtain ⟨hr,hpr,_⟩ := mem_filter.mp (mem_filter.mp hi).1
    exact (valid_row he n).1 i (Nat.mem_primesLE.mpr ⟨(mem_range.mp hr).le,hpr⟩)
  have hd' : (10000000000:ℝ) ≤ k := by exact_mod_cast hk
  have hs := initial (H:=level k) (by omega : 16≤z) (z_bounds hk hn hu cut).2 htop cut
  refine ⟨hx,hy,ha,?_,hyl,?_,?_,exp_pos _,?_,
    fun i hi => (hg i hi).1,fun i hi => (hg i hi).2.1,fun i hi => (hg i hi).2.2,hv,
    fun i hi => local_rate (hv i hi).1 (by have := (hg i hi).1;omega),hl,hm,comp,
    herr _ _ hn hu he cut,hye,hs.trans (add_le_add le_rfl hsq),
    large_mark hlrg hn hu he cut (herr _ _ hn hu he cut),hy₂.trans (le_add_of_nonneg_right
      (div_nonneg hp (by norm_num)))⟩
  · change 3999/1000*log (sized n 8) ≤ log (level k)
    rw [sized_log]
    linarith
  · rw [sized_log]
    linarith [log_floor hn]
  · rw [sized_log,sized_log]
    unfold Dynamic.Cut.B
    ring
  rw [← log_le_log_iff (by unfold sized;positivity) (by unfold sized;positivity),
    sized_log,sized_log]
  linarith

theorem one_comparison :
    ∀ᶠ k : ℕ in atTop, ∀ n z t : ℕ, 2^k ≤ n → n < 2*2^k → Even n →
      (∀ l : ℕ, l ≤ z ↔ l^8<n) → (∀ l : ℕ, l ≤ t ↔ l^6<n) → Compare k n z t →
      (main k n z ≤ 1000*log n*(keep k n).card ∧
       len k ≤ 128000*(k+1)^2*(keep k n).card) ∧
      (target k n ∨ Three.Labels.ProductGroup k n) := by
  obtain ⟨w,hh⟩ := assembled_inputs
  filter_upwards [hh,eventually_ge_atTop (30000:ℕ)] with k h hk n z t hn hu he cut ct hc
  have hi := h n z t hn hu he cut ct hc
  exact ⟨Slice.retain (by omega) hu hi,no_triples hk hn hu hi⟩

#print axioms assembled_inputs
#print axioms one_comparison
end
end GN53.Packets.Slice.Front
