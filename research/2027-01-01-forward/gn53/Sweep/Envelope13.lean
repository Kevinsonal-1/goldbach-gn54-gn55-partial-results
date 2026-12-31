import Mathlib
namespace GN53.Sweep
open Real Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 1800000

def slope (j : ℕ) : ℝ := if 3072 ≤ j then 29/153600*j-21/50 else 0
def pre (j : ℕ) : ℝ := ∑ i∈range j,slope i

lemma slope_pos (i : ℕ) : 0 ≤ slope i := by
  unfold slope
  split
  · rename_i h;linarith [show (3072:ℝ)≤ i by exact_mod_cast h]
  exact le_rfl

lemma pre_low {j : ℕ} (h : j≤3072) : pre j=0 := by
  apply sum_eq_zero
  intro i hi
  exact ite_eq_right (by have := mem_range.mp hi;omega : ¬3072≤ i)

lemma pre_high {j : ℕ} (h : 3072≤j) :
    pre j=((j:ℝ)-3072)*(29/307200*(j+3071)-21/50) := by
  induction j,h using Nat.le_induction with
  | base => rw [pre_low le_rfl];norm_num
  | succ j h ih =>
    rw [pre,sum_range_succ,←pre,ih,slope,ite_eq_left h]
    push_cast
    ring

theorem margin {j : ℕ} (h : 3072≤j) (hu : j≤21504) :
    pre j+2501/2500*((j-3071:ℕ)+pre (j-3071)) ≤ (j:ℝ)*slope j := by
  rw [pre_high h,slope,ite_eq_left h]
  by_cases h₁ : j≤6143
  · rw [pre_low (by omega : j-3071≤3072),Nat.cast_sub (by omega : 3071≤j)]
    push_cast
    linarith only [sq_nonneg ((j:ℝ)-5298),Nat.cast_nonneg (α:=ℝ) j,
      show (j:ℝ)≤6143 by exact_mod_cast h₁]
  rw [pre_high (by omega : 3072≤j-3071),Nat.cast_sub (by omega : 3071≤j)]
  push_cast
  have h₂ : (j:ℝ)≤21504 := by exact_mod_cast hu
  linarith only [h₂,pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) j) h₂ 2]

lemma fee {i : ℕ} (hi : 3072≤ i) :
    ((i:ℝ)+1)*(100001/100000/i) ≤ 2501/2500 := by
  have h : (3072:ℝ)≤ i := by exact_mod_cast hi
  rw [←mul_div_assoc,div_le_iff₀ (by linarith)]
  linarith

lemma budget {j : ℕ} (hj : 3072≤j) :
    ∑ i∈Icc 3072 j, (1+slope (j-i))=(j-3071:ℕ)+pre (j-3071) := by
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,Nat.card_Icc,
    show j+1-3072=j-3071 by omega]
  refine congrArg (fun x:ℝ => ((j-3071:ℕ):ℝ)+x) ?_
  unfold pre
  apply sum_bij' (fun i _ => j-i) (fun i _ => j-i)
  · intro i h
    have := mem_Icc.mp h
    exact mem_range.mpr (by omega)
  · intro i h
    have := mem_range.mp h
    exact mem_Icc.mpr (by omega)
  · intro i h
    have := mem_Icc.mp h
    omega
  · intro i h
    have := mem_range.mp h
    omega
  · intro i _;rfl

#print axioms margin
#print axioms fee
#print axioms budget
end
end GN53.Sweep
