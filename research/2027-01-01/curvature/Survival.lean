import Mathlib
namespace CurvatureSurvival
open Finset

/-- Only occupied boxes are counted. No upper bound on the number of
    candidate paths in a box is used here. -/
theorem cover {α β : Type*} [DecidableEq β] (A : Finset α) (B : Finset β)
    (reach : α → Finset β) (C : ℕ) (hc : ∀ x ∈ A, (reach x).card ≤ C)
    (h : ∀ y ∈ B, ∃ x ∈ A, y ∈ reach x) : B.card ≤ A.card * C := by
  calc
    _ ≤ (A.biUnion reach).card :=
      card_le_card (fun _ hy => mem_biUnion.mpr (h _ hy))
    _ ≤ ∑ x ∈ A, (reach x).card := card_biUnion_le
    _ ≤ ∑ _x ∈ A, C := sum_le_sum hc
    _ = _ := by simp

/-- A local overlap along the same chronological binary tree has to exceed
    the chosen threshold. The index is the initial block number. -/
theorem forced (s : ℕ) (H J P Q : ℕ → ℕ → ℝ) (C B ε : ℝ)
    (hc : 0 < C) (hb : 0 < B)
    (hp : ∀ l i, 0 ≤ P l i ∧ P l i ≤ H l i)
    (hq : ∀ l i, 0 ≤ Q l i ∧ Q l i ≤ H l i)
    (leaf : ∀ i, i < 2^s → C*B*H 0 i ≤ ε)
    (step : ∀ l i, l < s → i+2^(l+1) ≤ 2^s → H (l+1) i ≤ C*J l i)
    (root : ε^(2^s) < C*B*H s 0) :
    ∃ l i, l < s ∧ i+2^(l+1) ≤ 2^s ∧
      B * Q l i * P l (i+2^l) < J l i := by
  by_contra! hf
  have hw : ∀ l : ℕ, l ≤ s → ∀ i, i + 2^l ≤ 2^s →
      C*B*H l i ≤ ε^(2^l) := by
    intro l
    induction l with
    | zero =>
      intro _ i hi
      simp only [pow_zero, pow_one] at *
      exact leaf i (by omega)
    | succ l ih =>
      intro hl i hi
      have ht : 2^(l+1) = 2^l + 2^l := by rw [pow_succ]; omega
      have hsmall : i + 2^l ≤ 2^s := (Nat.add_le_add_left (by rw [ht]; exact Nat.le_add_right _ _) i).trans hi
      have h1 := ih (by omega) i hsmall
      have h2 := ih (by omega) (i+2^l) (by omega)
      obtain ⟨hu,hu'⟩ := hq l i
      obtain ⟨hv,hv'⟩ := hp l (i+2^l)
      have hm : 0 ≤ C*B := (mul_pos hc hb).le
      calc
        _ ≤ C*B*(C*J l i) := mul_le_mul_of_nonneg_left (step l i hl hi) hm
        _ ≤ C*B*(C*(B*Q l i*P l (i+2^l))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hf l i hl hi) hc.le) hm
        _ = (C*B*Q l i)*(C*B*P l (i+2^l)) := by ring
        _ ≤ ε^(2^l) * ε^(2^l) := by
          exact mul_le_mul ((mul_le_mul_of_nonneg_left hu' hm).trans h1)
            ((mul_le_mul_of_nonneg_left hv' hm).trans h2)
            (mul_nonneg hm hv) ((mul_nonneg hm (hu.trans hu')).trans h1)
        _ = _ := by rw [← pow_add, ht]
  exact (not_le_of_gt root) (hw s le_rfl 0 (by simp))

/-- If a box containing an input pair has velocities within d*X and
    positions within d²*X, its d-step outputs fit in a bounded
    multiple of the same box. -/
theorem shear {d X dx dv ax av : ℤ}
    (hd : 0 ≤ d)
    (hs : |dx| ≤ d^2*X) (hv : |dv| ≤ d*X)
    (ha : |ax| ≤ 6*d^2*X) (hb : |av| ≤ 6*d*X) :
    |dx + d*dv + ax| ≤ 8*d^2*X ∧ |dv + av| ≤ 7*d*X := by
  constructor
  · calc
      _ ≤ |dx + d*dv| + |ax| := abs_add_le ..
      _ ≤ |dx| + |d*dv| + |ax| := by gcongr; exact abs_add_le ..
      _ ≤ d^2*X + d*(d*X) + 6*d^2*X := by rw [abs_mul, abs_of_nonneg hd]; gcongr
      _ = _ := by ring
  · exact (abs_add_le ..).trans (by linarith)

#print axioms cover
#print axioms forced
#print axioms shear
end CurvatureSurvival
