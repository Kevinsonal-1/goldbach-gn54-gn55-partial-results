import Convert11
namespace GN53.Packets.Slice.Front
open Real Finset Filter Barycenter.BV Chen
open Barycenter.BV.Dynamic.Cut (Range)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

def sized (n : ℕ) (u : ℝ) := exp (log n/u)
lemma sized_log (n : ℕ) (u : ℝ) : log (sized n u) = log n/u := log_exp _
lemma sized_upper {t n u : ℕ} (ht : 0<t) (hu : 0<u) (hs : t^u<n) :
    (t:ℝ) ≤ sized n u := by
  have h := log_le_log (by positivity : 0<(t:ℝ)^u) (by exact_mod_cast hs.le : (t:ℝ)^u ≤ n)
  rw [log_pow] at h
  rw [← log_le_log_iff (by positivity) (by unfold sized;positivity),sized_log,
    le_div_iff₀ (by positivity)]
  linarith

def Large (k w : ℕ) :=
  10000000000 ≤ k ∧ 1000000 ≤ w ∧ From w ∧ 1000 ≤ log w ∧ w ≤ k ∧
  16000*(log ((w^w:ℕ):ℝ)+4) ≤ k

theorem large : ∃ w, ∀ᶠ k in atTop, Large k w := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨w,hw,hs,hl⟩ := ((eventually_ge_atTop (1000000:ℕ)).and
    (eventually_from.and (hg.eventually_ge_atTop 1000))).exists
  refine ⟨w,?_⟩
  filter_upwards [eventually_ge_atTop (10000000000:ℕ),eventually_ge_atTop w,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop
      (16000*(log ((w^w:ℕ):ℝ)+4))] with k hk h₀ h₁
  exact ⟨hk,hw,hs,hl,h₀,h₁⟩

lemma log_floor {k n : ℕ} (hn : 2^k≤n) : (k:ℝ)/2 ≤ log n := by
  have hl := log_le_log (by positivity : 0<(2:ℝ)^k) (by exact_mod_cast hn : (2:ℝ)^k ≤ n)
  rw [log_pow] at hl
  linarith only [hl,mul_le_mul_of_nonneg_left (by linarith [Real.log_two_gt_d9] :
    (1:ℝ)/2 ≤ log 2) (Nat.cast_nonneg k)]

lemma z_large {k n z w : ℕ} (h : Large k w) (hn : 2^k ≤ n) (hu : n < 2*2^k)
    (cut : ∀ l : ℕ, l ≤ z ↔ l^8<n) : 1000000 ≤ z ∧ w≤z := by
  obtain ⟨hk,hw,_,_,hw',_⟩ := h
  have hl := (z_bounds hk hn hu cut).1
  have hh := Nat.le_self_pow (by decide : (3:ℕ)≠0) (k+1)
  omega

lemma original_range {k n z w : ℕ} (h : Large k w) (hn : 2^k ≤ n) (hu : n < 2*2^k)
    (he : Even n) (cut : ∀ l : ℕ, l ≤ z ↔ l^8<n) : Range (X k n) z w (sized n 8) := by
  obtain ⟨hz,hw'⟩ := z_large h hn hu cut
  obtain ⟨_,hw,hf,hl,_,h₀⟩ := h
  have hc : (z:ℝ) ≤ sized n 8 := by
    simpa using sized_upper (by omega : 0<z) (by decide : 0<8) ((cut _).mp le_rfl)
  have hs : Barycenter.BV.Valid (X k n) z.primesLE := (valid_row he z).1
  refine ⟨input (by omega : 4*len k ≤ 5*len k) _ _,show 0 < level k by unfold level;positivity,
    by omega,hf,hl,hw',hc,⟨hs,fun i hi => rate_prime (hs i hi).1 (singleton k n i)⟩,?_⟩
  rw [sized_log]
  linarith only [h₀,log_floor hn]

lemma bounds {n z i : ℕ} (hn : 0<n) (cut : ∀ l : ℕ, l ≤ z ↔ l^8<n) (hi : i∈marked n) :
    z < i ∧ sized n 8 ≤ (i:ℝ) ∧ (i:ℝ) ≤ sized n (24/7) := by
  obtain ⟨hm,hl⟩ := mem_filter.mp hi
  obtain ⟨_,hp,h₀,_⟩ := mem_filter.mp hm
  have hh : 0 < i := hp.pos
  have h₁ := log_le_log (by positivity : 0 < (n:ℝ)) (by exact_mod_cast h₀ : (n:ℝ) ≤ (i:ℝ)^8)
  change i^24<n^7 at hl
  have h₂ := log_le_log (by positivity : 0 < (i:ℝ)^24)
    (by exact_mod_cast hl.le : (i:ℝ)^24 ≤ (n:ℝ)^7)
  rw [log_pow] at h₁
  rw [log_pow,log_pow] at h₂
  push_cast at h₁ h₂
  refine ⟨lt_of_not_ge (fun h => h₀.not_gt ((cut i).mp h)),?_,?_⟩
  · rw [← log_le_log_iff (by unfold sized;positivity) (by positivity),sized_log]
    linarith
  rw [← log_le_log_iff (by positivity) (by unfold sized;positivity),sized_log]
  linarith

#print axioms large
#print axioms original_range
#print axioms bounds
end
end GN53.Packets.Slice.Front
