import Mathlib
open Finset
noncomputable section
namespace GN53.ChenPair

def exceeding (s : Finset ℕ) (M C : ℕ → ℝ) : Finset ℕ :=
  s.filter fun i => 276/100 * M i < C i

theorem heavy (s : Finset ℕ) (M C J : ℕ → ℝ)
    (hs : 0 < ∑ i ∈ s, M i)
    (hav : -(3/1000) * ∑ i ∈ s, M i ≤ ∑ i ∈ s, J i)
    (hz : ∀ i ∈ s, J i + 2782/1000 * M i ≤ C i)
    (hc : ∀ i ∈ s, C i ≤ 17*M i) :
    (∑ i ∈ s, M i) < 1000 * ∑ i ∈ exceeding s M C, M i := by
  have h := sum_le_sum hz
  rw [sum_add_distrib,←mul_sum] at h
  have g : (∑ i ∈ s, C i) ≤
      276/100 * (∑ i ∈ s, M i) + (17-276/100) * (∑ i ∈ exceeding s M C, M i) := by
    rw [exceeding,sum_filter,mul_sum,mul_sum,←sum_add_distrib]
    apply sum_le_sum
    intro i hi
    split
    · linarith [hc i hi]
    · rename_i hn
      linarith
  linarith only [hs,hav,h,g]

theorem proportion (s : Finset ℕ) (M C J : ℕ → ℝ)
    (hs : 0 < ∑ i ∈ s, M i)
    (hav : -(3/1000) * ∑ i ∈ s, M i ≤ ∑ i ∈ s, J i)
    (hz : ∀ i ∈ s, J i + 2782/1000 * M i ≤ C i)
    (hc : ∀ i ∈ s, C i ≤ 17*M i)
    (hm : (s.card:ℝ) * (∑ i ∈ s, M i^2) ≤ 100 * (∑ i ∈ s, M i)^2) :
    s.card < 100000000 * (exceeding s M C).card := by
  let a := exceeding s M C
  have h := heavy s M C J hs hav hz hc
  have hsq := pow_lt_pow_left₀ h hs.le (by decide : (2:ℕ)≠0)
  have ha : a ⊆ s := filter_subset _ _
  have hcs := (sq_sum_le_card_mul_sum_sq (s:=a) (f:=M)).trans
    (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg ha (fun i _ _ => sq_nonneg (M i)))
      (Nat.cast_nonneg _))
  have hsp : 0 < (s.card:ℝ) := by
    by_contra! hn
    have he : s = ∅ := card_eq_zero.mp (by exact_mod_cast (le_antisymm hn (Nat.cast_nonneg _)))
    simp [he] at hs
  have hu : (s.card:ℝ) < 100000000 * (a.card:ℝ) := by
    apply lt_of_mul_lt_mul_right _ (sq_nonneg (∑ i ∈ s, M i))
    change (∑ i ∈ s, M i)^2 < (1000 * ∑ i ∈ a, M i)^2 at hsq
    rw [mul_pow] at hsq
    linarith only [mul_lt_mul_of_pos_left hsq hsp,
      mul_le_mul_of_nonneg_left hcs hsp.le,
      mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α:=ℝ) a.card)]
  exact_mod_cast hu

#print axioms heavy
#print axioms proportion
end GN53.ChenPair
