import Steps11
namespace GN53.Net
open Real
noncomputable section
set_option maxHeartbeats 1400000

lemma tail {x : ℝ} (h : 15 ≤ x) (hu : x < 15+1/100) :
    exp (4-(x+1/20)) ≤ fee U x ∧ exp (4-(x+1/20)) ≤ fee V x := by
  have h₀ := idx (by linarith : 0 ≤ x)
  have h₁ : (1499:ℝ)<cell x ∧ (cell x:ℝ)<1501 := by constructor <;> linarith
  have h₂ : 1499 < cell x ∧ cell x < 1501 := by exact_mod_cast h₁
  have he : cell x = 1500 := by omega
  obtain ⟨_,ha,_,hb,_⟩ := of_decide_eq_true (slopes (i:=1499) (by decide) (by decide))
  have h₃ : 50034 ≤ exp 11 := by
    rw [show (11:ℝ) = ↑(11:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact le_trans (by norm_num : (50034:ℝ) ≤ (27/10)^11)
      (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9] : 27/10 ≤ exp 1) 11)
  have h₄ : exp (4-(x+1/20)) ≤ 1/50034 := by
    refine le_trans (exp_le_exp.mpr (by linarith : 4-(x+1/20) ≤ -(11:ℝ))) ?_
    rw [exp_neg,←one_div]
    exact one_div_le_one_div_of_le (by norm_num) h₃
  have aux (A : ℕ → ℕ) (hm : A 1501 ≤ A 1500) (hl : 30000 ≤ A 1501) :
      exp (4-(x+1/20)) ≤ fee A x := by
    have hv := (sides A (by linarith : 0 ≤ x) (by rw [he];exact hm)).1
    rw [he] at hv
    have hv' : (30000:ℝ) ≤ val A x := le_trans (by exact_mod_cast hl) hv
    refine le_trans h₄ ?_
    rw [fee,le_div_iff₀ (by unfold M;linarith)]
    unfold M
    linarith
  exact ⟨aux U ha anchor.2.2.1,aux V hb anchor.2.2.2⟩

lemma decrease {i : ℕ} (hl : 100 ≤ i) (hu : i ≤ 300) :
    U i + i*1000000 ≤ 363000000 := by
  induction i,hl using Nat.le_induction with
  | base => exact Nat.add_le_add_right anchor.1 _
  | succ i hi ih =>
    obtain ⟨hm,_,_,_,h,_⟩ := of_decide_eq_true (slopes hi (by omega))
    rw [ite_eq_left (by omega : i<300)] at h
    have := ih (by omega)
    omega

lemma upper {x : ℝ} (hx : 1 ≤ x) (hu : x ≤ 3) :
    1+fee U x ≤ 363/100/x := by
  have hi := idx (by linarith : 0≤x)
  have h₀ := (middle hx (by linarith)).1
  have h₁ : cell x ≤ 300 := by exact_mod_cast (show (cell x:ℝ) ≤ 300 by linarith)
  have hs : val U x + M*x ≤ 363000000 := by
    by_cases he : cell x = 300
    · have ht := (sides U (by linarith : 0≤x) (next_cell hx (by linarith)).1).2
      have hh : (U (cell x):ℝ)+(cell x:ℝ)*1000000 ≤ 363000000 := by
        exact_mod_cast decrease h₀ h₁
      rw [he] at hh ht
      norm_num at hh
      unfold M
      linarith
    have h₂ : (U (cell x):ℝ)+(cell x:ℝ)*1000000 ≤ 363000000 := by
      exact_mod_cast decrease h₀ h₁
    have h₃ : (U (cell x+1):ℝ)+((cell x:ℝ)+1)*1000000 ≤ 363000000 := by
      exact_mod_cast decrease (i:=cell x+1) (by omega) (by omega)
    unfold val line M
    linarith only [mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hi.2.le),
      mul_le_mul_of_nonneg_left h₃ (sub_nonneg.mpr hi.1)]
  have hp : 0 < x := by linarith
  unfold fee M
  unfold M at hs
  field_simp
  linarith

lemma lower : fee V (394/100) ≤ 3/100 := by
  have hc : cell (394/100) = 394 := by unfold cell;norm_num
  have h := (sides V (by norm_num : (0:ℝ) ≤ 394/100)
    (next_cell (by norm_num : (1:ℝ) ≤ 394/100) (by norm_num)).2).2
  rw [hc] at h
  have hh : V 394 ≤ 11820000 := by decide +kernel
  have hv : (V 394:ℝ) ≤ 11820000 := by exact_mod_cast hh
  rw [fee,div_le_iff₀ (by unfold M; norm_num)]
  unfold M
  linarith

#print axioms tail
#print axioms upper
#print axioms lower
end
end GN53.Net
