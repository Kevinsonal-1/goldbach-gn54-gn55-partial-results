import Envelope10
namespace Barycenter.BV.Dynamic
open Finset Real Filter
noncomputable section
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1024

def ramp (a b : ℝ) := 4/log b - 1/log a
def pot (a b m : ℝ) :=
  c₀*(4/log a + 4*(log (log b) - log (log a)) - (log b-log a)/log a) +
  (m-c₀*b)/b*ramp a b

lemma ramp_pos {a b : ℝ} (ha : 1<a) (hb : a≤b) (hu : b ≤ a^4) : 0≤ramp a b := by
  have h := log_le_log (by linarith : 0<b) hu
  rw [Real.log_pow,Nat.cast_ofNat] at h
  rw [ramp,sub_nonneg,div_le_div_iff₀ (log_pos ha) (log_pos (ha.trans_le hb))]
  linarith

lemma inc {a b c m : ℝ} (ha : 1<a) (hb : a≤b) (hc : b≤c) (hu : c≤a^4)
    (hm : m≤c₀*b) : pot a b m ≤ pot a c m := by
  have h₀ : 0 < b := by linarith
  have h₁ := h₀.trans_le hc
  have hl := log_pos (ha.trans_le hb)
  have hl' := log_pos (ha.trans_le (hb.trans hc))
  have h₃ := log_le_log h₀ hc
  have hr := ramp_pos ha (hb.trans hc) hu
  have hr' : ramp a c ≤ ramp a b :=
    by unfold ramp; linarith [div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤4) hl h₃]
  have hm' : (m-c₀*b)/b*ramp a b ≤ (m-c₀*b)/c*ramp a c := by
    have h := sub_nonpos.mpr hm
    exact (mul_le_mul_of_nonpos_left hr' (div_nonpos_of_nonpos_of_nonneg h h₀.le)).trans
      (mul_le_mul_of_nonneg_right ((div_le_div_iff₀ h₀ h₁).mpr (mul_le_mul_of_nonpos_left hc h)) hr)
  have h₄ := Real.log_le_sub_one_of_pos (div_pos h₀ h₁)
  rw [Real.log_div h₀.ne' h₁.ne'] at h₄
  have h₅ := Real.log_le_sub_one_of_pos (div_pos hl hl')
  rw [Real.log_div hl.ne' hl'.ne'] at h₅
  have h₆ : (1-b/c)*ramp a c ≤ 4*(log (log c)-log (log b))-(log c-log b)/log a := by
    refine (mul_le_mul_of_nonneg_right (by linarith : 1-b/c ≤ log c-log b) hr).trans ?_
    have he : (log c-log b)*ramp a c =
        4*(1-log b/log c)-(log c-log b)/log a := by
      unfold ramp
      field_simp
    rw [he]
    linarith
  have h₇ : (m-c₀*c)/c*ramp a c = (m-c₀*b)/c*ramp a c - c₀*((1-b/c)*ramp a c) := by
    field_simp
    ring
  unfold pot
  rw [h₇]
  simp only [sub_div] at h₆ hm' h₇ ⊢
  linarith only [mul_le_mul_of_nonneg_left h₆ cpos.le,hm']

lemma weighted (T : Finset ℕ) {a b : ℝ} (hf : From a) (ha : 1<a) (hab : a≤b)
    (hb : b ≤ a^4) (hs : ∀ i∈T, i.Prime)
    (lo : ∀ i∈T, a ≤ (i:ℝ)) (hi : ∀ i∈T, (i:ℝ) ≤ b) :
    ∑ i∈T, (4-log i/log a)*(1/(i:ℝ)) ≤ pot a b (∑ i∈T, log i) := by
  induction T using Finset.induction_on_max generalizing b with
  | empty =>
    simp only [sum_empty]
    refine le_trans ?_ (inc ha le_rfl hab hb (show 0 ≤ c₀*a from mul_nonneg cpos.le (by linarith)))
    have h₁ := log_pos ha
    have h₂ : 0<a := by linarith
    have h : pot a a 0 = c₀/log a := by
      unfold pot ramp
      field_simp
      ring
    rw [h]
    exact div_nonneg cpos.le h₁.le
  | insert l T hlt ih =>
    have hn : l∉T := fun h => (lt_irrefl _) (hlt l h)
    have h₁ := lo l (mem_insert_self _ _)
    have h₂ := hi l (mem_insert_self _ _)
    have h₄ : ∀ i∈insert l T, (i:ℝ) ≤ l := by
      intro i h
      rcases mem_insert.mp h with rfl|h'
      · exact le_rfl
      exact_mod_cast (hlt i h').le
    specialize ih h₁ (h₂.trans hb) (fun i h => hs i (mem_insert_of_mem h))
      (fun i h => lo i (mem_insert_of_mem h)) (fun i h => h₄ i (mem_insert_of_mem h))
    refine le_trans ?_ (inc ha h₁ h₂ hb (theta_bound _ (hf _ h₁) hs h₄))
    rw [sum_insert hn,sum_insert hn]
    have h₅ : 0 < (l:ℝ) := by linarith
    have h₆ := log_pos (ha.trans_le h₁)
    have h₇ := log_pos ha
    refine le_trans (add_le_add_right ih _) ?_
    unfold pot ramp
    apply le_of_eq
    field_simp
    ring

lemma log10_bound : log 10 ≤ 231/100 := by
  have h := Real.log_le_log (by norm_num : (0:ℝ)<10^100) (by norm_num : (10:ℝ)^100 ≤ 2^333)
  rw [Real.log_pow,Real.log_pow] at h
  push_cast at h
  linarith [Real.log_two_lt_d9]

lemma cost_sum {z : ℕ} (T : Finset ℕ) (hz : 10000≤z) (hf : From z) (hl : 1000≤log z)
    (hp : ∀ i∈T, i.Prime) (lo : ∀ i∈T,z< i) (hi : ∀ i∈T,i ≤ z^10) :
    ∑ i∈T, cost (ratio z i)*(1/(i:ℝ)) ≤ 1731/100 := by
  have hv := medium (a:=z) (k:=10) T (by omega) hf hl (by decide) hp
    (fun i h => (lo i h).le) hi
  let S := T.filter fun i => i ≤ z^4
  have sub : S ⊆ T := filter_subset _ _
  have hs : ∀ i∈S,Nat.Prime i := fun i h => hp i (sub h)
  have h₁ : (1:ℝ)<z := by exact_mod_cast (show 1<z by omega)
  have hpos : (0:ℝ)<z := by linarith
  have h₂ : (z:ℝ) ≤ (z:ℝ)^4 := le_self_pow₀ h₁.le (by decide)
  have hu : ∀ i∈S,(i:ℝ) ≤ (z:ℝ)^4 := fun i h => by exact_mod_cast (mem_filter.mp h).2
  have hh := weighted S hf h₁ h₂ le_rfl hs (fun i h => by exact_mod_cast (lo i (sub h)).le) hu
  have he := theta_bound S (hf _ h₂) hs hu
  have hm := mul_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he) (by positivity : 0≤(z:ℝ)^4))
    (ramp_pos h₁ h₂ le_rfl)
  unfold pot at hh
  have hh' : ∑ i∈S, (4-log i/log z)*(1/(i:ℝ)) ≤ c₀*(4/log z + 4*log 4 - 3) := by
    refine hh.trans ((add_le_of_nonpos_right hm).trans_eq ?_)
    rw [Real.log_pow,Nat.cast_ofNat,Real.log_mul (by norm_num) (by linarith : log z ≠ 0)]
    have hl' : 0 < log z := by linarith
    field_simp
    ring
  have split : ∑ i∈T, cost (ratio z i)*(1/(i:ℝ)) =
      51/8*(∑ i∈T, (1:ℝ)/i) + ∑ i∈S, (4-log i/log z)*(1/(i:ℝ)) := by
    unfold S
    rw [mul_sum,sum_filter,← sum_add_distrib]
    refine sum_congr rfl fun i h => ?_
    have hi₀ : 0 < (i:ℝ) := by exact_mod_cast (hp i h).pos
    have hx : i ≤ z^4 ↔ log i/log z ≤ 4 := by
      rw [div_le_iff₀ (by linarith : 0<log z)]
      have hw := Real.log_le_log_iff hi₀ (by positivity : 0<(z:ℝ)^4)
      rw [Real.log_pow,Nat.cast_ofNat] at hw
      rw [hw]
      norm_cast
    rw [cost,ratio,add_mul]
    split
    · rename_i ha
      rw [max_eq_left (sub_nonneg.mpr (hx.mp ha))]
    · rename_i ha
      rw [max_eq_right (sub_nonpos.mpr (not_le.mp (mt hx.mpr ha)).le),zero_mul]
  have hb : log 4 ≤ 1387/1000 := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow,Nat.cast_ofNat]
    linarith [Real.log_two_lt_d9]
  have h₃ : 4/log z ≤ 4/1000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hl
  rw [split]
  unfold c₀ at hv hh'
  linarith [log10_bound]
#print axioms cost_sum
end
end Barycenter.BV.Dynamic
