import Harmonic13
namespace GN53.Narrow
open Real Finset
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 1800000

def slope (j : ℕ) : ℝ :=
  if 3072 ≤ j then
    if j < 4608 then (j:ℝ)/3840-774/1000
    else 566/3072000*j-425/1000
  else 0
def pre (j : ℕ) := ∑ i∈range j,slope i

lemma slope_pos (i : ℕ) : 0 ≤ slope i := by
  unfold slope
  split
  · rename_i h
    split
    · linarith [show (3072:ℝ)≤ i by exact_mod_cast h]
    rename_i hh
    linarith [show (4608:ℝ)≤ i by exact_mod_cast le_of_not_gt hh]
  exact le_rfl

lemma pre_low {j : ℕ} (h : j≤3072) : pre j=0 := by
  apply sum_eq_zero
  intro i hi
  exact ite_eq_right (by have := mem_range.mp hi;omega : ¬3072≤ i)

lemma pre_mid {j : ℕ} (h : 3072≤j) (hu : j≤4608) :
    pre j=((j:ℝ)-3072)*((j+3071)/7680-774/1000) := by
  induction j,h using Nat.le_induction with
  | base => rw [pre_low le_rfl];norm_num
  | succ j h ih =>
    rw [pre,sum_range_succ,←pre,ih (by omega),slope,ite_eq_left h,
      ite_eq_left (by omega : j<4608)]
    push_cast
    ring

lemma pre_high {j : ℕ} (h : 4608≤j) :
    pre j=(4608-3072)*((4608+3071)/7680-774/1000)+
      ((j:ℝ)-4608)*(283/3072000*(j+4607)-425/1000) := by
  induction j,h using Nat.le_induction with
  | base => rw [pre_mid (by decide) le_rfl];norm_num
  | succ j h ih =>
    rw [pre,sum_range_succ,←pre,ih,slope,ite_eq_left (by omega : 3072≤j),
      ite_eq_right (by omega : ¬j<4608)]
    push_cast
    ring

theorem margin {j : ℕ} (h : 3072≤j) (hu : j≤18432) :
    pre j+2501/2500*((j-3071:ℕ)+pre (j-3071)) ≤ (j:ℝ)*slope j := by
  rw [slope,ite_eq_left h,Nat.cast_sub (by omega : 3071≤j)]
  have h₂ : (j:ℝ)≤18432 := by exact_mod_cast hu
  by_cases h₁ : j<4608
  · rw [pre_mid h h₁.le,ite_eq_left h₁,pre_low (by omega : j-3071≤3072)]
    push_cast
    linarith only [sq_nonneg ((j:ℝ)-3841),h₂,Nat.cast_nonneg (α:=ℝ) j]
  rw [pre_high (by omega : 4608≤j),ite_eq_right h₁]
  by_cases h₃ : j≤6143
  · rw [pre_low (by omega : j-3071≤3072)]
    push_cast
    linarith only [sq_nonneg ((j:ℝ)-5429),h₂,Nat.cast_nonneg (α:=ℝ) j]
  by_cases h₄ : j≤7679
  · rw [pre_mid (by omega : 3072≤j-3071) (by omega),
      Nat.cast_sub (by omega : 3071≤j)]
    push_cast
    have lo : (6144:ℝ) ≤ j := by exact_mod_cast (by omega : 6144≤j)
    have hi : (j:ℝ)≤7679 := by exact_mod_cast h₄
    linarith only [lo,hi,mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]
  rw [pre_high (by omega : 4608≤j-3071),Nat.cast_sub (by omega : 3071≤j)]
  push_cast
  linarith only [h₂,pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) j) h₂ 2]

#print axioms margin
end
end GN53.Narrow
