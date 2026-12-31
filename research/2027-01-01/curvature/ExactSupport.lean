import Mathlib
namespace CurvatureExact
open Finset

/-- Count actual endpoint states in the union of the predecessor sets.
    Repeated paths ending at the same state never increase the left side. -/
theorem moment {α β : Type*} [DecidableEq β]
    (S T : Finset α) (A : Finset β) (pre : α → Finset β)
    (h : S ⊆ T) (hc : ∀ y ∈ A, ∃ x ∈ S, y ∈ pre x) (p : ℕ) :
    A.card^(p+1) ≤ S.card^p * ∑ x ∈ T, (pre x).card^(p+1) := by
  let f : α → ℕ := fun x => (pre x).card
  have hu : A.card ≤ ∑ x ∈ S, f x :=
    (card_le_card (show A ⊆ S.biUnion pre from
      fun _ hy => mem_biUnion.mpr (hc _ hy))).trans card_biUnion_le
  have ht := pow_sum_le_card_mul_sum_pow (s := S) (f := f)
    (fun _ _ => Nat.zero_le _) p
  simp only [Nat.cast_id] at ht
  exact ((Nat.pow_le_pow_left hu _).trans ht).trans
    (Nat.mul_le_mul_left _ (sum_le_sum_of_subset h))

/-- A product of two occupation counts estimated by iterating two
    one-dimensional moment bounds, without an independence assumption. -/
theorem rectangle {α β ι : Type*} (A : Finset α) (B : Finset β)
    (points : α → Finset ι) (weight : ι → β → ℕ) (U V p : ℕ)
    (hA : (∑ x ∈ A, (points x).card^(p+1)) ≤ U)
    (hB : ∀ u, (∑ v ∈ B, weight u v ^ (p+1)) ≤ V) :
    (∑ x ∈ A, ∑ v ∈ B, (∑ u ∈ points x, weight u v)^(p+1)) ≤ U * V := by
  refine le_trans ?_ (Nat.mul_le_mul_right V hA)
  rw [sum_mul]
  apply sum_le_sum
  intro x _
  calc
    _ ≤ ∑ v ∈ B, (points x).card^p * ∑ u ∈ points x, weight u v^(p+1) := by
      apply sum_le_sum
      intro v _
      simpa using pow_sum_le_card_mul_sum_pow (s := points x)
        (f := fun u => weight u v) (fun _ _ => Nat.zero_le _) p
    _ = (points x).card^p * ∑ u ∈ points x, ∑ v ∈ B, weight u v^(p+1) := by
      rw [← mul_sum, sum_comm (s := B)]
    _ ≤ (points x).card^p * ∑ _u ∈ points x, V :=
      Nat.mul_le_mul_left _ (sum_le_sum fun u _ => hB u)
    _ = (points x).card^(p+1) * V := by simp [pow_succ, mul_assoc]

/-- The logarithmic cost of a q-th moment loss through a binary tree.
    If q is at least twice its depth, at least half the exponent survives. -/
theorem decay (s : ℕ) (q D : ℝ) (W : ℕ → ℕ → ℝ)
    (hq : 2 * (s : ℝ) + 1 ≤ q) (hD : 0 ≤ D)
    (leaf : ∀ i, i < 2^s → D ≤ W 0 i)
    (step : ∀ l i, l < s → i + 2^(l+1) ≤ 2^s →
      (q-1) * (W l i + W l (i+2^l)) ≤ q * W (l+1) i) :
    D * 2^s ≤ 2 * W s 0 := by
  have hq0 : 0 < q := by linarith [(Nat.cast_nonneg s : (0:ℝ) ≤ s)]
  have hq1 : 0 ≤ q-1 := by linarith [(Nat.cast_nonneg s : (0:ℝ) ≤ s)]
  have hw : ∀ l : ℕ, l ≤ s → ∀ i, i + 2^l ≤ 2^s →
      (q-l) * (D * (2:ℝ)^l) ≤ q * W l i := by
    intro l
    induction l with
    | zero =>
      intro _ i hi
      simp only [pow_zero] at hi
      simpa using mul_le_mul_of_nonneg_left (leaf i (by omega)) hq0.le
    | succ l ih =>
      intro hl i hi
      have ht : (2:ℕ)^(l+1) = 2^l + 2^l := by rw [pow_succ]; omega
      rw [ht] at hi
      have h1 := ih (by omega) i ((Nat.add_le_add_left (Nat.le_add_right _ _) i).trans hi)
      have h2 := ih (by omega) (i+2^l) (by omega)
      have he := step l i hl (by rwa [ht])
      have hh := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hq1
      have hx := mul_le_mul_of_nonneg_left he hq0.le
      have ht0 : 0 ≤ (l : ℝ) * (D * (2:ℝ)^l) := by positivity
      apply le_of_mul_le_mul_left _ hq0
      rw [Nat.cast_succ, pow_succ]
      linarith only [hh, hx, ht0]
  have h0 := hw s le_rfl 0 (by simp)
  have hf : 0 ≤ (q-2*s) * (D * (2:ℝ)^s) :=
    mul_nonneg (by linarith) (by positivity)
  apply le_of_mul_le_mul_left _ hq0
  linarith only [h0, hf]

#print axioms moment
#print axioms rectangle
#print axioms decay
end CurvatureExact
