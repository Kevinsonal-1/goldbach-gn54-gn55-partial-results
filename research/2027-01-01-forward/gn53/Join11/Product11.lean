import Euler11
import Mass
namespace GN53.Packets.Slice.Front
open Real Finset Filter Barycenter.BV GN53.ThetaNet GN53.ChenMean Chen
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

lemma weight_ratio {k n z t : ℕ} (hz : 1000000 ≤ z) (ht : z≤t)
    (hL : 1000000 ≤ log z) (hn : 0<n) (he : Even n) (hg : ∀ i≥z, Good i)
    (h : n ≤ (z+1)^8) (hs : z^8<n) (hu : n≤(t+1)^6) :
    gain (X k n) t.primesLE ≤ 7501/10000*gain (X k n) z.primesLE := by
  have h₀ : - (∑ i∈interval z t,rate (X k n) i) ≤ log (7501/10000) := by
    linarith only [sum_floor (k:=k) hz hn h hg ht hL,log_ratio hz ht hL hs hu]
  have h₁ : gain (X k n) (interval z t) ≤ 7501/10000 := by
    refine le_trans ?_ ((exp_le_exp.mpr h₀).trans_eq (exp_log (by norm_num)))
    rw [←sum_neg_distrib,exp_sum]
    apply prod_le_prod₀
    · exact fun i h => sub_nonneg.mpr ((valid_row (k:=k) he t).1 i (mem_sdiff.mp h).1).2.2.2.le
    intro i _
    linarith only [add_one_le_exp (-rate (X k n) i)]
  have h₂ : 0 ≤ gain (X k n) z.primesLE :=
    prod_nonneg fun i hi => sub_nonneg.mpr ((valid_row (k:=k) he z).1 i hi).2.2.2.le
  have h₃ := mul_le_mul_of_nonneg_right h₁ h₂
  unfold gain interval at h₃
  rw [prod_sdiff (Dynamic.Front.sub_primes ht)] at h₃
  exact h₃

lemma sixth {n : ℕ} (hn : 1 ≤ n) : ∃ t : ℕ, ∀ l : ℕ, l ≤ t ↔ l^6<n := by
  let S := (range n).filter fun l => l^6<n
  have hs : S.Nonempty := ⟨0,by simp [S,show 0<n by omega]⟩
  refine ⟨S.max' hs,fun l => ⟨fun h =>
    lt_of_le_of_lt (Nat.pow_le_pow_left h 6) (mem_filter.mp (max'_mem S hs)).2,fun h =>
      le_max' S l (mem_filter.mpr ⟨mem_range.mpr
        ((Nat.le_self_pow (by decide : (6:ℕ)≠0) l).trans_lt h),h⟩)⟩⟩

theorem comparison :
    ∀ᶠ k : ℕ in atTop, ∀ n z t : ℕ, 2^k ≤ n → n < 2*2^k → Even n →
      (∀ l : ℕ, l ≤ z ↔ l^8<n) → (∀ l : ℕ, l ≤ t ↔ l^6<n) →
      raw k n ≤ 6558/10000 → Compare k n z t := by
  obtain ⟨j,hj⟩ := eventually_atTop.mp eventually_good
  filter_upwards [mass_upper,eventually_ge_atTop (10000000000:ℕ),eventually_ge_atTop j]
    with k hm hk hj' n z t hn hu he cut ct hr
  have hz := (z_bounds hk hn hu cut).1
  have h₀ := Nat.le_self_pow (by decide : (3:ℕ)≠0) (k+1)
  have hg (i : ℕ) (hi : z ≤ i) := hj i (by omega)
  have hn' : 0<n := (show 0<2^k by positivity).trans_le hn
  have hs := (cut z).mp le_rfl
  have h₁ := le_of_not_gt (fun h => (Nat.not_succ_le_self z) ((cut _).mpr h))
  have h₂ := le_of_not_gt (fun h => (Nat.not_succ_le_self t) ((ct _).mpr h))
  have hzt : z ≤ t := (ct z).mpr ((Nat.pow_le_pow_right (by omega) (by decide : 6≤8)).trans_lt hs)
  have hL : 1000000 ≤ log z := by
    have hl : 2^(k/9) ≤ z := (cut _).mpr (by
      rw [←pow_mul]
      exact lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide : 1<2) (by omega)) hn)
    have h := log_floor hl
    linarith only [h,show (2000000:ℝ) ≤ ↑(k/9:ℕ) by
      exact_mod_cast (show 2000000 ≤ k/9 by omega)]
  have h₃ := weight_ratio (k:=k) (by omega : 1000000 ≤ z) hzt hL hn' he hg h₁ hs h₂
  have h₄ : 0 ≤ gain (X k n) z.primesLE :=
    prod_nonneg fun i hi => sub_nonneg.mpr ((valid_row (k:=k) he z).1 i hi).2.2.2.le
  have h₅ : 0 ≤ gain (X k n) t.primesLE :=
    prod_nonneg fun i hi => sub_nonneg.mpr ((valid_row (k:=k) he t).1 i hi).2.2.2.le
  have h₆ := (hm n hn hu).trans (mul_le_mul_of_nonneg_left hr (by positivity))
  have h₇ := mul_le_mul h₆ h₃ h₅ (by positivity)
  change (Ydata k n).mass / (Nat.totient 1:ℝ)*gain (X k n) t.primesLE ≤
    492/1000*((((5*len k:ℕ):ℝ)-((4*len k:ℕ):ℝ)) / (Nat.totient 1:ℝ)*gain (X k n) z.primesLE)
  rw [Nat.totient_one,Nat.cast_one,div_one,div_one]
  push_cast
  linarith only [h₇,mul_nonneg (Nat.cast_nonneg (α:=ℝ) (len k)) h₄]

theorem last_sum :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, 2^k ≤ n → n < 2*2^k → Even n →
      raw k n ≤ 6558/10000 →
      len k ≤ 128000*(k+1)^2*(keep k n).card ∧
      (target k n ∨ Three.Labels.ProductGroup k n) := by
  filter_upwards [one_comparison,comparison] with k h hc n hn hu he hr
  have hp : 1≤n := (show 0<2^k by positivity).trans_le hn
  obtain ⟨z,cz⟩ := cutoff hp
  obtain ⟨t,ct⟩ := sixth hp
  have hh := h n z t hn hu he cz ct (hc n z t hn hu he cz ct hr)
  exact ⟨hh.1.2,hh.2⟩

#print axioms weight_ratio
#print axioms comparison
#print axioms last_sum
end
end GN53.Packets.Slice.Front
