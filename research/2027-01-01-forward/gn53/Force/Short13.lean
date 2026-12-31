import Connect
open Finset Real Filter GN53.Packets GN53.Packets.Slice Barycenter.BV
open GN53.Packets.Slice.Front AnalyticNumberTheory.PrimeDistribution
open scoped Classical
noncomputable section
open GN53.ChenMean
namespace GN53.Sweep
set_option maxHeartbeats 2400000

-- Adapted from ../knapsack-chen/Mass.lean, GN53.ChenMean.short_psi.
lemma short_psi :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, 2^k ≤ n → n < 2*2^k →
    ∀ i m : ℕ, 0 < i → 2 ≤ m → n ≤ m^10 → i*m ≤ low k n →
    Chebyshev.psi ((top k n:ℝ)/i) - Chebyshev.psi ((low k n:ℝ)/i) ≤
      10001/10000*((len k:ℝ)/i) := by
  obtain ⟨C,hC,h⟩ := abs_psi_sub_id_le_log_power ((2:ℕ):ℝ)
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop (10000000000:ℕ),hg.eventually_ge_atTop (800000000*C)]
    with k hk h₀ n hn hu i m hi h₂ h₅ hlow
  have hkn := (Nat.lt_two_pow_self (n:=k)).le.trans hn
  have hc : 800000000*C ≤ log n :=
    le_trans h₀ (log_le_log (by exact_mod_cast (by omega : 0 < k)) (Nat.cast_le.mpr hkn))
  obtain ⟨_,_,hx,ht,_⟩ := scale (by omega) hn hu
  have hp : 0 < (i:ℝ) := by positivity
  have hk' : (10000000000:ℝ) ≤ k := by exact_mod_cast hk
  have hlog : (k:ℝ)+1 ≤ 3*log n := by
    have hh := log_le_log (by positivity : (0:ℝ)<2^k) (by exact_mod_cast hn : (2:ℝ)^k ≤ n)
    rw [log_pow] at hh
    nlinarith [Real.log_two_gt_d9]
  have hl : (n:ℝ) ≤ 128*((k:ℝ)+1)*len k := by exact_mod_cast (size_nat hk hn hu).2.2
  have hd : (n:ℝ) ≤ 384*log n*len k := by nlinarith [Nat.cast_nonneg (α:=ℝ) (len k)]
  have hh (x : ℕ) (h₁ : low k n ≤ x) (h₃ : x ≤ n) :
      |Chebyshev.psi ((x:ℝ)/i) - (x:ℝ)/i| ≤ (len k:ℝ)/i/20000 := by
    have hu' : (m:ℝ) ≤ (x:ℝ)/i := by
      rw [le_div_iff₀ hp,mul_comm]
      exact_mod_cast hlow.trans h₁
    have h₂' : (2:ℝ) ≤ m := by exact_mod_cast h₂
    have hr := h (h₂'.trans hu')
    rw [Real.rpow_natCast] at hr
    have hu'' := log_le_log (by exact_mod_cast (by omega : 0 < n))
      (by exact_mod_cast h₅ : (n:ℝ) ≤ (m:ℝ)^10)
    rw [log_pow,Nat.cast_ofNat] at hu''
    have hf := log_le_log (by linarith : (0:ℝ) < m) hu'
    have hg' : log n ≤ 10*log ((x:ℝ)/i) := by linarith
    have hx' : 0 < log ((x:ℝ)/i) := by linarith
    have he : 20000*C*x ≤ len k*(log ((x:ℝ)/i))^2 := by
      have hh' := mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr h₃).trans hd) hC.le
      have hl' := mul_le_mul_of_nonneg_right hc
        (mul_nonneg (by linarith : 0 ≤ log n) (Nat.cast_nonneg (len k)))
      have hs := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hg' 2)
        (Nat.cast_nonneg (α:=ℝ) (len k))
      linarith only [hh',hl',hs,show 0 ≤ (log ((x:ℝ)/i))^2*len k by positivity]
    refine hr.trans ?_
    field_simp
    linarith only [he]
  have h₁ := (abs_le.mp (hh _ hx ht)).2
  have h₃ := (abs_le.mp (hh _ le_rfl (hx.trans ht))).1
  have eq : (top k n:ℝ)/i = (low k n:ℝ)/i + (len k:ℝ)/i := by
    rw [←add_div,←Nat.cast_add]
    congr 2
    have := (size_nat hk hn hu).2.1
    unfold low top
    omega
  linarith only [h₁,h₃,eq]

#print axioms short_psi
end GN53.Sweep
