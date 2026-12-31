import Grid
open Finset Real
noncomputable section
namespace GN53.ChenGrid
set_option maxHeartbeats 2000000

def cost (i j : ℕ) : ℝ := 24576*w i / ((i:ℝ)*j*(s i-j:ℕ))

lemma tele {l u : ℕ} (h : l ≤ u) (f : ℕ → ℝ) :
    ∑ j ∈ Ico l u, (f (j+1) - f j) = f u - f l := by
  induction u, h using Nat.le_induction with
  | base => simp
  | succ u hu ih =>
    rw [sum_Ico_succ_top hu,ih]
    ring

lemma single {j : ℕ} (hl : 7168 ≤ j) (hu : j < 14336) :
    10000000000/(j:ℝ) ≤ H (j+1) - (H j:ℝ) := by
  have he : 10000000000 + (j:ℝ)*H j ≤ (j:ℝ)*H (j+1) := by
    exact_mod_cast (show 10000000000 + j*H j ≤ j*H (j+1) from hc_all hl hu)
  rw [div_le_iff₀ (by exact_mod_cast (show 0 < j by omega))]
  linarith

lemma row {i : ℕ} (hl : 3072 ≤ i) (hu : i < 8192) :
    ∑ j ∈ Ico (a i) (r i+1), cost i j ≤ ((C (i+1):ℝ) - C i)/10000000000 := by
  have hi : 0 < (i:ℝ) := by exact_mod_cast (by omega : 0 < i)
  have hs : 0 < (s i:ℝ) := by exact_mod_cast (by unfold s; omega : 0 < s i)
  have ha : a i ≤ r i+1 := by unfold a r; omega
  let f := fun j => (H j:ℝ) - H (s i-j+1)
  have hh : ∑ j ∈ Ico (a i) (r i+1), cost i j ≤
      24576*w i/((i:ℝ)*s i*10000000000) * (f (r i+1)-f (a i)) := by
    rw [←tele ha,mul_sum]
    apply sum_le_sum
    intro j hj
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hj
    unfold a at h₁
    unfold r at h₂
    have hj₁ := single (j:=j) (by omega) (by omega)
    have hj₂ := single (j:=s i-j) (by unfold s; omega) (by unfold s; omega)
    have hj₃ : (s i:ℝ) = j + ((s i-j:ℕ):ℝ) := by
      exact_mod_cast (show s i = j+(s i-j) by unfold s; omega)
    have hj₄ : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
    have hj₅ : 0 < ((s i-j:ℕ):ℝ) := by exact_mod_cast (show 0 < s i-j by unfold s; omega)
    have hb : 10000000000/(j:ℝ)+10000000000/((s i-j:ℕ):ℝ) ≤ f (j+1)-f j := by
      unfold f
      rw [show s i-(j+1)+1=s i-j by unfold s; omega]
      linarith only [hj₁,hj₂]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by positivity))
    unfold cost
    apply le_of_eq
    field_simp
    rw [hj₃]
    ring
  have he : 24576*(w i:ℝ)*(H (r i+1)+ (H (s i-a i+1):ℝ)) + (i:ℝ)*s i*C i ≤
      24576*(w i:ℝ)*(H (a i)+(H (s i-r i):ℝ)) + (i:ℝ)*s i*C (i+1) := by
    have := rc_all hl hu
    unfold Row at this
    exact_mod_cast this
  refine hh.trans ?_
  unfold f
  rw [show s i-(r i+1)+1=s i-r i by unfold s r; omega]
  field_simp
  linarith only [he]

theorem grid_upper :
    ∑ i ∈ Ico 3072 8192, ∑ j ∈ Ico (a i) (r i+1), cost i j ≤ 65559/100000 := by
  refine (sum_le_sum (fun i hi => row (mem_Ico.mp hi).1 (mem_Ico.mp hi).2)).trans ?_
  rw [←sum_div,tele (by decide : 3072 ≤ 8192) (fun i => (C i:ℝ))]
  have he : (C 8192:ℝ) ≤ 6555900000 := by exact_mod_cast end_point
  linarith only [he,Nat.cast_nonneg (α:=ℝ) (C 3072)]

#print axioms row
#print axioms grid_upper
end GN53.ChenGrid
