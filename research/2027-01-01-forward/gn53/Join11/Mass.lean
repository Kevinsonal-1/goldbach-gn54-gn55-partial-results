import Connect
open Finset Real Filter GN53.Packets GN53.Packets.Slice Barycenter.BV
open GN53.Packets.Slice.Front AnalyticNumberTheory.PrimeDistribution
open scoped Classical
noncomputable section
namespace GN53.ChenMean
set_option maxHeartbeats 2400000

def raw (k n : ℕ) := ∑ i ∈ Ioc (cut k) (top k n/cut k),
  16*coeff k n (log n) i / (i:ℝ)

variable {k n : ℕ}

lemma support_low (hk : 2200 ≤ k) (hn : 2^k ≤ n) (hu : n < 2*2^k)
    {i : ℕ} (hc : coeff k n (log n) i ≠ 0) : i * cut k ≤ low k n := by
  have hm : i^3<n^2 := by
    by_cases h : Mark n i True
    · exact (range_mark h).2.1
    by_cases h' : Mark n i False
    · exact (range_mark h').2.1
    simp [coeff,side,h,h'] at hc
  by_contra! h
  unfold low at h
  exact (lt_irrefl _) (support hk hn hu (coeff_support k n _ _ hc) hm
    (by omega : n-5*len k ≤ i*cut k)).2

lemma mass_formula (hk : 2200 ≤ k) (hn : 2^k ≤ n) (hu : n < 2*2^k) :
    (Ydata k n).mass = ∑ i ∈ Ioc (cut k) (top k n/cut k),
      16*coeff k n (log n) i * (Chebyshev.psi ((top k n:ℝ)/i) - Chebyshev.psi ((low k n:ℝ)/i)) := by
  obtain ⟨h₀,_,hy,_⟩ := scale hk hn hu
  let a := fun i => (coeff k n (log n) i:ℂ)
  have he : actualMass a (low k n) (cut k) =
      ∑ i ∈ Ioc (cut k) (top k n/cut k), line a (low k n) (cut k) i := by
    apply sum_subset (Ioc_subset_Ioc le_rfl (Nat.div_le_div_right hy))
    intro i hi hh
    have hc : coeff k n (log n) i = 0 := by
      by_contra he'
      exact hh (mem_Ioc.mpr ⟨(mem_Ioc.mp hi).1,
        (Nat.le_div_iff_mul_le (by omega : 0 < cut k)).mpr (support_low hk hn hu he')⟩)
    simp [line,a,hc]
  change 16*portion (coeff k n (log n)) (top k n) (low k n) (cut k) 1 0 = _
  have h₁ : 1 ≤ cut k := by omega
  rw [decode _ hy h₁,← mass_eq _ _ _ h₁,← mass_eq _ _ _ h₁]
  change 16*(actualMass a _ _ - actualMass a _ _).re = _
  rw [he,actualMass,←sum_sub_distrib,Complex.re_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [a,line,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    sub_zero,Chebyshev.psi,Nat.floor_natCast,Nat.floor_div_natCast]
  ring

lemma short_psi :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, 2^k ≤ n → n < 2*2^k →
    ∀ i : ℕ, 0 < i → i*cut k ≤ low k n →
    Chebyshev.psi ((top k n:ℝ)/i) - Chebyshev.psi ((low k n:ℝ)/i) ≤
      10001/10000*((len k:ℝ)/i) := by
  obtain ⟨C,hC,h⟩ := abs_psi_sub_id_le_log_power ((2:ℕ):ℝ)
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop (10000000000:ℕ),hg.eventually_ge_atTop (200000000*C)]
    with k hk h₀ n hn hu i hi hlow
  have hkn := (Nat.lt_two_pow_self (n:=k)).le.trans hn
  have hc : 200000000*C ≤ log n :=
    le_trans h₀ (log_le_log (by exact_mod_cast (by omega : 0 < k)) (Nat.cast_le.mpr hkn))
  obtain ⟨h₂,hy,hx,ht,h₅,_⟩ := scale (by omega) hn hu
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
    have hu' : (cut k:ℝ) ≤ (x:ℝ)/i := by
      rw [le_div_iff₀ hp,mul_comm]
      exact_mod_cast hlow.trans h₁
    have h₂' : (2:ℝ) ≤ cut k := by exact_mod_cast h₂
    have hr := h (h₂'.trans hu')
    rw [Real.rpow_natCast] at hr
    have hu'' := log_le_log (by exact_mod_cast (by omega : 0 < n))
      (by exact_mod_cast h₅ : (n:ℝ) ≤ (cut k:ℝ)^5)
    rw [log_pow,Nat.cast_ofNat] at hu''
    have hf := log_le_log (by linarith : (0:ℝ)<cut k) hu'
    have hg' : log n ≤ 5*log ((x:ℝ)/i) := by linarith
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

theorem mass_upper :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, 2^k ≤ n → n < 2*2^k →
    (Ydata k n).mass ≤ 10001/10000*len k*raw k n := by
  filter_upwards [short_psi,eventually_ge_atTop (10000000000:ℕ)] with k h hk n hn hu
  rw [mass_formula (by omega) hn hu,raw,mul_sum]
  apply sum_le_sum
  intro i hi
  by_cases he : coeff k n (log n) i = 0
  · simp [he]
  have hc := (bounded (by omega) hn hu (logs hk hn hu).1.le le_rfl i).1
  have hh := h n hn hu i (lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hi).1)
    (support_low (by omega) hn hu he)
  refine (mul_le_mul_of_nonneg_left hh (mul_nonneg (by norm_num) hc)).trans_eq ?_
  ring

#print axioms mass_formula
#print axioms short_psi
#print axioms mass_upper
end GN53.ChenMean

