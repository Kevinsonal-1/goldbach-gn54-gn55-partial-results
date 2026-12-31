import Sharp11
namespace Barycenter.BV.Dynamic.Cut
open Finset Real
noncomputable section
set_option maxHeartbeats 2000000

abbrev D : ℝ := 3948/1000
abbrev B : ℝ := 7/3
abbrev e : ℝ := 1/100000
def mass (x : ℝ) := c₀*(e+log B-log x)
def bound (x m : ℝ) :=
  c₀*((log B-log (D-B)-log x+log (D-x))/D+e/(D-B))+(m-mass x)/(D-x)

lemma downward {x y m : ℝ} (hx : 1≤x) (hy : x≤y) (hb : y≤B) (hm : m ≤ mass y) :
    bound y m ≤ bound x m := by
  have h₀ : 0<x := by linarith
  have h₁ : 0<y := by linarith
  have h₂ : 0<D-y := by unfold D;unfold B at hb;linarith
  have h₃ : 0<D-x := by linarith
  have h₄ : (m-mass y)/(D-y) ≤ (m-mass y)/(D-x) :=
    (div_le_div_iff₀ h₂ h₃).mpr
      (mul_le_mul_of_nonpos_left (by linarith) (sub_nonpos.mpr hm))
  have a := log_le_sub_one_of_pos (div_pos h₁ h₀)
  have b := log_le_sub_one_of_pos (div_pos h₂ h₃)
  rw [log_div h₁.ne' h₀.ne',le_sub_iff_add_le,le_div_iff₀ h₀] at a
  rw [log_div h₂.ne' h₃.ne',le_sub_iff_add_le,le_div_iff₀ h₃] at b
  have h₅ : (log y-log x)/(D-x) ≤ (log y-log x+log (D-x)-log (D-y))/D := by
    rw [div_le_div_iff₀ h₃ (by unfold D;norm_num)]
    linarith only [a,b]
  have h₆ : (m-mass y)/(D-x) = (m-mass x)/(D-x)+c₀*((log y-log x)/(D-x)) := by
    unfold mass
    field_simp
    ring
  rw [h₆] at h₄
  unfold bound
  have h := mul_le_mul_of_nonneg_left h₅ cpos.le
  simp only [add_div,sub_div] at h h₄ ⊢
  linarith only [h,h₄]

lemma at_tail {a b x : ℝ} (ha : 1 < a) (hl : 100000 ≤ log a) (hf : From a)
    (hb : log b = B*log a) (hb' : 0<b) (hx : a≤x) (T : Finset ℕ)
    (hxb : x≤b) (hp : ∀ i∈T,i.Prime) (lo : ∀ i∈T,x≤(i:ℝ)) (hi : ∀ i∈T,(i:ℝ)≤b) :
    ∑ i∈T, 1/(i:ℝ) ≤ mass (log x/log a) := by
  have hn : 0 < a := by linarith
  have hn' := hn.trans_le hx
  have lx := log_pos (ha.trans_le hx)
  have la := log_pos ha
  have lxb := log_le_log hn hx
  have ht := abel T (a:=x) (b:=b) (fun u h => hf u (hx.trans h))
    (ha.trans_le hx) hxb hp lo hi
  have h := theta_bound T (hf b (hx.trans hxb)) hp hi
  have h' : 1/log x ≤ e := by
    unfold e
    exact one_div_le_one_div_of_le (by norm_num) (hl.trans lxb)
  refine ht.trans ?_
  unfold allowance mass
  have hn'' : 0<log b := log_pos ((ha.trans_le hx).trans_le hxb)
  refine (add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr h) (mul_pos hb' hn'').le)).trans ?_
  rw [hb,log_mul (by unfold B;norm_num) la.ne',log_div lx.ne' la.ne']
  exact mul_le_mul_of_nonneg_left (by linarith) cpos.le

lemma sweep {a b : ℝ} (ha : 1<a) (hl : 100000 ≤ log a) (hf : From a)
    (hb : log b = B*log a) (hb' : 0<b) (T : Finset ℕ)
    (hp : ∀ i∈T,i.Prime) (hi : ∀ i∈T,(i:ℝ)≤b)
    {x : ℝ} (hx : a≤x) (hxb : x≤b) (lo : ∀ i∈T,x≤(i:ℝ)) :
    ∑ i∈T, (1/(i:ℝ))/(D-log i/log a) ≤ bound (log x/log a) (∑ i∈T,1/(i:ℝ)) := by
  have la := log_pos ha
  have span {u v : ℝ} (h : a≤u) (h' : u≤v) (hu : v≤b) :
      1≤log u/log a ∧ log u/log a ≤ log v/log a ∧ log v/log a ≤ B := by
    have h₁ : 0<a := by linarith
    exact ⟨(one_le_div la).mpr (log_le_log h₁ h),div_le_div_of_nonneg_right
      (log_le_log (h₁.trans_le h) h') la.le,(div_le_iff₀ la).mpr
      ((log_le_log ((h₁.trans_le h).trans_le h') hu).trans_eq hb)⟩
  induction T using Finset.induction_on_min generalizing x with
  | empty =>
    simp only [sum_empty]
    obtain ⟨hx',hxb',hh⟩ := span hx hxb le_rfl
    refine le_trans ?_ (downward hx' hxb' hh
      (by simpa using (at_tail ha hl hf hb hb' (hx.trans hxb) ∅ le_rfl (by simp) (by simp) (by simp))))
    rw [hb,mul_div_cancel_right₀ _ la.ne']
    unfold bound mass
    ring_nf
    exact le_rfl
  | insert l T hlt ih =>
    have hn : l∉T := fun h => (lt_irrefl _) (hlt l h)
    have h₁ := lo l (mem_insert_self _ _)
    have h₂ := hi l (mem_insert_self _ _)
    have h₃ : ∀ i∈insert l T,(l:ℝ) ≤ i := by
      intro i h
      rcases mem_insert.mp h with rfl|h'
      · exact le_rfl
      exact_mod_cast (hlt i h').le
    specialize ih (fun i h => hp i (mem_insert_of_mem h)) (fun i h => hi i (mem_insert_of_mem h))
      (hx.trans h₁) h₂ (fun i h => h₃ i (mem_insert_of_mem h))
    obtain ⟨hx',hl',hu'⟩ := span hx h₁ h₂
    refine le_trans ?_ (downward hx' hl' hu' (at_tail ha hl hf hb hb' (hx.trans h₁) _ h₂ hp h₃ hi))
    rw [sum_insert hn,sum_insert hn]
    refine (add_le_add_right ih _).trans_eq ?_
    unfold bound
    ring

#print axioms sweep
end
end Barycenter.BV.Dynamic.Cut
