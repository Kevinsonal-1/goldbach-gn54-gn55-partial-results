import Abel11
namespace Barycenter.BV.Dynamic.Cut
open Finset Real
noncomputable section
set_option maxHeartbeats 1500000

lemma numeric (m : ℝ) (hm : m ≤ mass 1) : bound 1 m ≤ 3675/10000 := by
  have h : log (B*(D-1)/(D-B)) ≤ 23/11*log 2 := by
    have hx := log_le_log (by unfold B D;norm_num : (0:ℝ)<(B*(D-1)/(D-B))^11)
      (by unfold B D;norm_num : (B*(D-1)/(D-B))^11 ≤ (2:ℝ)^23)
    rw [log_pow,log_pow] at hx
    push_cast at hx
    linarith
  rw [log_div (by unfold B D; norm_num) (by unfold B D; norm_num),
    log_mul (by unfold B; norm_num) (by unfold D; norm_num)] at h
  unfold bound
  rw [log_one]
  refine le_trans (add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr hm) (by unfold D;norm_num))) ?_
  unfold e c₀ D B at *
  linarith only [h, Real.log_two_lt_d9]

lemma weighted {a b : ℝ} (ha : 1<a) (hl : 100000 ≤ log a) (hf : From a)
    (hb : log b = B*log a) (hb' : 0<b) (hab : a≤b) (T : Finset ℕ)
    (hp : ∀ i∈T,i.Prime) (lo : ∀ i∈T,a≤(i:ℝ)) (hi : ∀ i∈T,(i:ℝ)≤b) :
    ∑ i∈T, (1/(i:ℝ))/(D-log i/log a) ≤ 3675/10000 := by
  have ht := sweep ha hl hf hb hb' T hp hi le_rfl hab lo
  have hm := at_tail ha hl hf hb hb' le_rfl T hab hp lo hi
  rw [div_self (log_pos ha).ne'] at ht hm
  exact ht.trans (numeric _ hm)

def depth (a : ℝ) (i : ℕ) := D-log i/log a
lemma depth_ok {a b : ℝ} {l : ℕ} (ha : 1<a) (hb : log b = B*log a)
    (lo : a≤(l:ℝ)) (hi : (l:ℝ)≤b) :
    1 ≤ depth a l ∧ depth a l ≤ 3 := by
  have h₁ : 0<a := by linarith
  have h₂ := (one_le_div (log_pos ha)).mpr (log_le_log h₁ lo)
  have h₃ := (div_le_iff₀ (log_pos ha)).mpr ((log_le_log (h₁.trans_le lo) hi).trans_eq hb)
  unfold depth D
  unfold B at h₃
  constructor <;> linarith

theorem bill {a b : ℝ} (ha : 1<a) (hl : 100000 ≤ log a) (hf : From a)
    (hb : log b = B*log a) (hb' : 0<b) (hab : a≤b) (T : Finset ℕ)
    (hp : ∀ i∈T,i.Prime) (lo : ∀ i∈T,a≤(i:ℝ)) (hi : ∀ i∈T,(i:ℝ)≤b)
    (g : ℕ → ℝ) (hg : ∀ i∈T,g i ≤ (100001/100000)*(1/(i:ℝ))) :
    ∑ i∈T, g i*(3624/1000/depth a i) ≤ 1332/1000 := by
  have h (i : ℕ) (h : i∈T) : g i*(3624/1000/depth a i) ≤
      (100001/100000)*(3624/1000)*((1/(i:ℝ))/(D-log i/log a)) := by
    have ht := (depth_ok ha hb (lo i h) (hi i h)).1
    refine (mul_le_mul_of_nonneg_right (hg i h) (by have : 0<depth a i := (by linarith); positivity)).trans_eq ?_
    unfold depth
    ring
  refine (sum_le_sum h).trans ?_
  rw [←mul_sum]
  exact (mul_le_mul_of_nonneg_left (weighted ha hl hf hb hb' hab T hp lo hi) (by norm_num :
    (0:ℝ) ≤ 100001/100000*(3624/1000))).trans (by norm_num)

#print axioms weighted
#print axioms bill
end
end Barycenter.BV.Dynamic.Cut
