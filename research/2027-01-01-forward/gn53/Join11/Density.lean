import Base9
-- Adaptation of ninth/Base9.lean, BVMedium. Use the eventual theta bound with
-- a tighter fixed constant for bands of logarithmic width log n / 24576.
open Finset Real Filter Barycenter.Sifting
open scoped Classical
noncomputable section
namespace GN53.ChenGrid
set_option maxHeartbeats 1300000
open scoped Topology
def c₀ : ℝ := 1000001/1000000
def From (a : ℝ) := ∀ b : ℝ, a ≤ b → Chebyshev.theta b ≤ c₀*b

lemma eventually_from : ∀ᶠ a : ℕ in atTop, From a := by
  have h := Chebyshev.tendsto_theta_div_atTop.eventually
    (gt_mem_nhds (show 1 < c₀ by unfold c₀; norm_num))
  obtain ⟨r,hr⟩ := eventually_atTop.mp h
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop r,
    eventually_ge_atTop (1:ℕ)] with a ha h₁ b hb
  have hp : (0:ℝ)<a := by exact_mod_cast h₁
  have h₂ : Chebyshev.theta b / b < c₀ := hr b (ha.trans hb)
  exact ((div_lt_iff₀ (hp.trans_le hb)).mp h₂).le

noncomputable def allowance (a b mass : ℝ) : ℝ :=
  c₀ * (1/log a + log (log b) - log (log a)) +
    (mass-c₀*b)/(b*log b)

lemma advance {a b c mass : ℝ} (hb : 1 < b) (hbc : b ≤ c) (hm : mass ≤ c₀*b) :
    allowance a b mass ≤ allowance a c mass := by
  have hb' : 0 < b := by linarith
  have hc' : 0 < c := by linarith
  have hlb := log_pos hb
  have hl := Real.log_le_log hb' hbc
  have h₁ : (mass-c₀*b)/(b*log b) ≤ (mass-c₀*b)/(c*log c) := by
    rw [div_le_div_iff₀ (by positivity) (by have := log_pos (hb.trans_le hbc); positivity)]
    exact mul_le_mul_of_nonpos_left (mul_le_mul hbc hl hlb.le hc'.le) (sub_nonpos.mpr hm)
  have h₂ := mul_le_mul_of_nonneg_left (log_progress hb hbc) (show 0≤c₀ by unfold c₀; norm_num)
  unfold allowance
  rw [← mul_div_assoc] at h₂
  rw [show (mass-c₀*c)/(c*log c) =
    (mass-c₀*b)/(c*log c) - c₀*(c-b)/(c*log c) by ring]
  linarith

lemma theta_bound (T : Finset ℕ) {b : ℝ} (hb : Chebyshev.theta b ≤ c₀*b)
    (hs : ∀ l ∈ T, Nat.Prime l) (hu : ∀ l ∈ T, (l:ℝ) ≤ b) :
    ∑ l ∈ T, log (l:ℝ) ≤ c₀*b := by
  apply le_trans _ hb
  rw [Chebyshev.theta_eq_sum_primesLE]
  apply sum_le_sum_of_subset_of_nonneg
  · intro l hl
    exact Nat.mem_primesLE.mpr ⟨Nat.le_floor (hu l hl),hs l hl⟩
  · intro l hl _
    exact log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hl).2.one_lt.le)

lemma abel (T : Finset ℕ) {a b : ℝ} (hfrom : From a) (ha : 1 < a) (hab : a ≤ b)
    (hs : ∀ l ∈ T, Nat.Prime l) (hl : ∀ l ∈ T, a ≤ (l:ℝ)) (hu : ∀ l ∈ T, (l:ℝ) ≤ b) :
    ∑ l ∈ T, (1:ℝ)/l ≤ allowance a b (∑ l ∈ T, log (l:ℝ)) := by
  induction T using Finset.induction_on_max generalizing b with
  | empty =>
    simp only [sum_empty]
    refine le_trans ?_ (advance ha hab (show 0 ≤ c₀*a from
      mul_nonneg (show 0≤c₀ by unfold c₀; norm_num) (by linarith)))
    have := log_pos ha
    have : 0 < a := by linarith
    unfold allowance
    field_simp
    linarith
  | insert l T hlt ih =>
    have hn : l ∉ T := fun h => (lt_irrefl _) (hlt l h)
    have h₁ := hl l (mem_insert_self _ _)
    have h₂ := hu l (mem_insert_self _ _)
    have h₃ := ha.trans_le h₁
    have h₄ : ∀ i ∈ insert l T, (i:ℝ) ≤ l := by
      intro i hi
      rcases mem_insert.mp hi with rfl|h
      · exact le_rfl
      exact_mod_cast (hlt i h).le
    specialize ih h₁ (fun i hi => hs i (mem_insert_of_mem hi))
      (fun i hi => hl i (mem_insert_of_mem hi)) (fun i hi => h₄ i (mem_insert_of_mem hi))
    refine le_trans ?_ (advance h₃ h₂ (theta_bound _ (hfrom _ h₁) hs h₄))
    rw [sum_insert hn,sum_insert hn]
    have h₅ : 0 < (l:ℝ) := by linarith
    have h₆ := log_pos h₃
    refine le_trans (add_le_add_right ih _) ?_
    unfold allowance
    apply le_of_eq
    field_simp
    ring
def stepLog (n : ℕ) := log n / 24576
def levelBin (n p : ℕ) : ℕ := ⌊log p / stepLog n⌋₊
def primes (n i : ℕ) := n.primesLE.filter (fun p => levelBin n p = i)

lemma bands {p n : ℕ} (hn : 0 < log n) (hp : 1 ≤ p) :
    (levelBin n p:ℝ)*stepLog n ≤ log p ∧ log p < ((levelBin n p:ℝ)+1)*stepLog n := by
  have h : 0 < stepLog n := by unfold stepLog; positivity
  exact ⟨(le_div_iff₀ h).mp (Nat.floor_le (div_nonneg (log_nonneg (by exact_mod_cast hp)) h.le)),
    (div_lt_iff₀ h).mp (Nat.lt_floor_add_one _)⟩

lemma density :
    ∀ᶠ n : ℕ in atTop, ∀ i : ℕ, 0 < i →
      ∑ p ∈ primes n i, 1/(p:ℝ) ≤ (100001/100000)/i := by
  obtain ⟨b,hb⟩ := eventually_atTop.1 eventually_from
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hg.eventually_ge_atTop (24576*((b:ℝ)+1000000))]
    with n h i hi
  change 24576*((b:ℝ)+1000000) ≤ log n at h
  have hn : 0 < log n := by linarith [Nat.cast_nonneg (α:=ℝ) b]
  have ht : (b:ℝ)+1000000 ≤ stepLog n := by unfold stepLog; linarith
  let x := exp (i*stepLog n)
  let y := exp ((i+1)*stepLog n)
  have hi' : (1:ℝ) ≤ i := by exact_mod_cast hi
  have ht' : 1000000 ≤ stepLog n := by linarith [Nat.cast_nonneg (α:=ℝ) b]
  have hs : stepLog n ≤ i*stepLog n := le_mul_of_one_le_left (by linarith) hi'
  have hx : 1 < x := one_lt_exp_iff.mpr (by linarith)
  have hy : x ≤ y := exp_le_exp.mpr (by linarith)
  have hy' : 0 < y := by linarith
  have hf : From x := by
    intro u hu
    exact hb b le_rfl u (le_trans (by unfold x; linarith [add_one_le_exp (i*stepLog n)] : (b:ℝ) ≤ x) hu)
  have hp (p : ℕ) (h : p ∈ primes n i) : p.Prime ∧ x ≤ p ∧ (p:ℝ) ≤ y := by
    obtain ⟨hp,he⟩ := mem_filter.mp h
    have hp' := (Nat.mem_primesLE.mp hp).2
    have he' := bands hn hp'.pos
    rw [he] at he'
    have hpr : (0:ℝ) < p := by exact_mod_cast hp'.pos
    exact ⟨hp',(le_log_iff_exp_le hpr).mp he'.1,(log_le_iff_le_exp hpr).mp he'.2.le⟩
  refine (abel _ hf hx hy (fun i h => (hp i h).1) (fun i h => (hp i h).2.1)
    (fun i h => (hp i h).2.2)).trans ?_
  have hm := theta_bound _ (hf _ hy) (fun i h => (hp i h).1) (fun i h => (hp i h).2.2)
  unfold allowance
  refine (add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr hm) (mul_pos hy' (log_pos (hx.trans_le hy))).le)).trans ?_
  have hi₀ : (0:ℝ) < i := by linarith
  have ht₀ : 0 < stepLog n := by linarith
  have ha := log_le_sub_one_of_pos (by positivity : 0 < ((i:ℝ)+1)/i)
  rw [log_div (by positivity) hi₀.ne',add_div,div_self hi₀.ne'] at ha
  unfold x y c₀
  rw [log_exp,log_exp,log_mul (by positivity) ht₀.ne',log_mul hi₀.ne' ht₀.ne',←div_div]
  have hh := div_le_div_of_nonneg_right (one_div_le_one_div_of_le (by norm_num) ht') hi₀.le
  rw [div_right_comm]
  simp only [div_eq_mul_inv] at hh ha ⊢
  linarith only [hh,ha,inv_pos.mpr hi₀]

#print axioms bands
#print axioms density
end GN53.ChenGrid

