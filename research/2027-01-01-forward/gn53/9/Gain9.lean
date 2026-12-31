import Base9
namespace Barycenter.BV
open Sifting Finset Real Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

lemma cheap {X : Data} (h : simple X.B) {l : ℕ} (hp : Nat.Prime l) :
    rate X l ≤ 1/((l:ℝ)-1) := by
  rw [rate,Nat.totient_prime hp,Nat.cast_sub hp.pos,Nat.cast_one]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h l)
    (by have : (2:ℝ) ≤ l := by exact_mod_cast hp.two_le
        linarith)

lemma comparison {X : Data} (h : simple X.B) {l : ℕ} (hp : Nat.Prime l) (hl : 16 < l) :
    1-4/(l:ℝ) ≤ (1-rate X l)^4 := by
  have h₁ : (16:ℝ)<l := by exact_mod_cast hl
  have h₂ : (0:ℝ)<l-1 := by linarith
  have h₃ : (0:ℝ)<l := by linarith
  have h₄ : (0:ℝ)≤1-1/((l:ℝ)-1) := by rw [sub_nonneg,div_le_iff₀ h₂];linarith
  refine le_trans ?_ (pow_le_pow_left₀ h₄ (sub_le_sub_left (cheap h hp) 1) 4)
  field_simp
  nlinarith only [mul_nonneg (show 0 ≤ 2*(l:ℝ)-5 by linarith) (sq_nonneg (l:ℝ)),
    show (l:ℝ) ≤ (l:ℝ)^2 by nlinarith]

lemma small_eighth {X : Data} (h : simple X.B) (ok : Valid X (16:ℕ).primesLE) :
    1/8 ≤ gain X (16:ℕ).primesLE := by
  have hp : (16:ℕ).primesLE = {2,3,5,7,11,13} := by decide
  have h₂ : rate X 2 = 0 := by
    have hc := (ok 2 (by decide)).2.2.2
    rw [rate,Nat.totient_prime (by decide : Nat.Prime 2)] at hc ⊢
    norm_num at hc ⊢
    have h0 : X.B 2 = ∅ := by exact_mod_cast hc
    simp [h0]
  have h₃ : ∀ i∈(16:ℕ).primesLE, (if i=2 then (1:ℝ) else if i=3 then 1/2 else 3/4) ≤ 1-rate X i := by
    intro i hi
    split
    · subst i; simp [h₂]
    · rename_i hne
      have hl := cheap h (ok i hi).1
      split
      · subst i; norm_num at hl; linarith
      · rename_i hn
        have h5 : 5 ≤ i := by rw [hp] at hi; simp at hi; omega
        have h5' : (5:ℝ) ≤ i := by exact_mod_cast h5
        have hu := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<4)
          (by linarith : (4:ℝ) ≤ i-1)
        linarith
  refine le_trans ?_ (prod_le_prod₀ (fun i _ => by split_ifs <;> norm_num) h₃)
  rw [hp]
  norm_num

lemma strong_floor {X : Data} {z : ℕ} (h : simple X.B) (hz : 16 ≤ z)
    (ok : Valid X z.primesLE) :
    1/(24*log z) ≤ gain X z.primesLE := by
  let T := z.primesLE.filter fun i => 16 < i
  have hT : T ⊆ z.primesLE := filter_subset _ _
  have h₁ := high_density T hz (fun i hi => (ok i (hT hi)).1)
    (fun i hi => (mem_filter.mp hi).2) (fun i hi => (Nat.mem_primesLE.mp (hT hi)).1)
  have h₂ : 1/(27*(log z)^4) ≤ (gain X T)^4 := by
    rw [gain,← prod_pow]
    refine h₁.trans (prod_le_prod₀ ?_ fun i hi =>
      comparison h (ok i (hT hi)).1 (mem_filter.mp hi).2)
    intro i hi
    have hh : (16:ℝ)< i := by exact_mod_cast (mem_filter.mp hi).2
    rw [sub_nonneg,div_le_iff₀ (by linarith : (0:ℝ)< i)]
    linarith
  have hl : 0 < log z := log_pos (by exact_mod_cast (show 1<z by omega))
  have h₃ : 1/(3*log z) ≤ gain X T := by
    apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ)≠0)
      (prod_nonneg fun i hi => sub_nonneg.mpr (ok i (hT hi)).2.2.2.le)
    refine le_trans ?_ h₂
    rw [div_pow,one_pow,mul_pow]
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_right (by norm_num : (27:ℝ)≤3^4) (by positivity))
  have ha : ∀ i∈(16:ℕ).primesLE, i ∈ z.primesLE := by
    intro i hi
    obtain ⟨hi,hp⟩ := Nat.mem_primesLE.mp hi
    exact Nat.mem_primesLE.mpr ⟨hi.trans hz,hp⟩
  have he : z.primesLE.filter (fun i => ¬16< i) = (16:ℕ).primesLE := by
    ext i
    simp only [mem_filter,Nat.mem_primesLE]
    grind
  have hh := mul_le_mul h₃ (small_eighth h (fun i hi => ok i (ha i hi))) (by norm_num)
    (le_trans (by positivity) h₃)
  rw [← he] at hh
  unfold T gain at hh
  rw [prod_filter_mul_prod_filter_not] at hh
  refine le_trans (le_of_eq ?_) hh
  field_simp
  ring
#print axioms strong_floor
end
end Barycenter.BV
