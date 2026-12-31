import Strong
namespace GN53.Slots
open Filter
open scoped Topology

theorem rate_bounds {k d n : ℕ} {p : ℕ → ℕ} (hk : 2200 ≤ k)
    (hn : 2^k ≤ n) (hn' : n < 2*2^k) (hg : Gap k n d p) (hd : slots k ≤ d) :
    (k:ℝ)*Real.logb 3 2 - 4*Real.logb 3 k - 14 ≤ d ∧
    (d:ℝ) ≤ (k:ℝ)*Real.logb 3 2 := by
  have hk' := (Nat.lt_two_pow_self (n:=k)).le.trans hn
  have hcap := packing (by omega) hk' hg
  have hpow : 3^d ≤ 2^k := by
    have hh := (Nat.mul_le_mul_right (3^d) (show 2 ≤ k by omega)).trans hcap
    omega
  have hup := Nat.le_log_of_pow_le (by decide) hpow
  have hnlog := Real.natLog_le_logb (2^k) 3
  have hklog := Real.natLog_le_logb k 3
  have hlt := Nat.lt_floor_add_one (Real.logb (3:ℕ) ((2^k:ℕ):ℝ))
  rw [Real.natFloor_logb_natCast] at hlt
  push_cast at hnlog hklog hlt
  rw [Real.logb_pow] at hnlog hlt
  have hl : (Nat.log 3 (2^k):ℝ) ≤ (d:ℝ) + 4*(Nat.log 3 k:ℝ) + 13 := by
    exact_mod_cast (show Nat.log 3 (2^k) ≤ d+4*Nat.log 3 k+13 by have := loss_four hk; omega)
  constructor
  · linarith only [hl,hklog,hlt]
  · exact (Nat.cast_le.mpr hup).trans hnlog

theorem optimal_rate {d : ℕ → ℕ}
    (h : ∀ᶠ k : ℕ in atTop, slots k ≤ d k ∧
      ∃ n p, 2^k ≤ n ∧ n < 2*2^k ∧ Gap k n (d k) p) :
    Tendsto (fun k => (d k:ℝ)/k) atTop (𝓝 (Real.logb 3 2)) := by
  have h1 : Tendsto (fun k : ℕ => Real.logb 3 k / k) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_pow_logb_div_mul_add_atTop (b:=3) 1 0 1 one_ne_zero).comp
        tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun k : ℕ => (14:ℝ)/k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hb : Tendsto (fun k : ℕ =>
      Real.logb 3 2 - 4*(Real.logb 3 k / k) - 14 / k) atTop (𝓝 (Real.logb 3 2)) := by
    simpa using ((tendsto_const_nhds (x:=Real.logb 3 2)).sub
      (h1.const_mul 4)).sub h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hb
    (tendsto_const_nhds (x:=Real.logb 3 2)) ?_ ?_
  · filter_upwards [h,eventually_ge_atTop (2200:ℕ)] with k hk hk'
    obtain ⟨hd,n,p,hn,hn',hg⟩ := hk
    have hpos : 0 < (k:ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hh := (rate_bounds hk' hn hn' hg hd).1
    change Real.logb 3 2 - 4*(Real.logb 3 k / k) - 14 / k ≤ (d k:ℝ)/k
    field_simp
    linarith
  · filter_upwards [h,eventually_ge_atTop (2200:ℕ)] with k hk hk'
    obtain ⟨hd,n,p,hn,hn',hg⟩ := hk
    have hpos : 0 < (k:ℝ) := by exact_mod_cast (by omega : 0 < k)
    apply (div_le_iff₀ hpos).mpr
    rw [mul_comm]
    exact (rate_bounds hk' hn hn' hg hd).2
#print axioms optimal_rate
end GN53.Slots
