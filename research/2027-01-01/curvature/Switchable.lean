import Mathlib

namespace CurvatureSwitchable
open Finset
open scoped Classical
noncomputable section

/-- Joint mass lost by discarding any boundary with a deficient choice count. -/
theorem loss {α ι : Type*} (S : Finset α) (I : Finset ι)
    (N : α → ι → ℕ) (B : ι → ℕ) :
    (∑ x ∈ S, ∏ j ∈ I, N x j) ≤
      (∑ x ∈ S, if ∀ j ∈ I, B j ≤ N x j then ∏ j ∈ I, N x j else 0) +
      ∑ i ∈ I, B i * ∑ x ∈ S, ∏ j ∈ I.erase i, N x j := by
  simp only [mul_sum]
  rw [sum_comm (s := I), ← sum_add_distrib]
  apply sum_le_sum
  intro x _
  split
  · exact Nat.le_add_right ..
  · next h =>
      push Not at h
      obtain ⟨i,hi,hl⟩ := h
      rw [zero_add, ← mul_prod_erase I (N x) hi]
      exact (Nat.mul_le_mul_right _ hl.le).trans
        (single_le_sum (f := fun i => B i * ∏ j ∈ I.erase i, N x j)
          (fun _ _ => Nat.zero_le _) hi)

/-- The factorial moment controls all solutions sitting at a boundary
    with two or more possible double-prime completions. -/
theorem uniqueMass {α : Type*} (S : Finset α) (D : α → ℕ) :
    (∑ x ∈ S, D x) ≤ (S.filter (fun x => D x = 1)).card +
      ∑ x ∈ S, D x * (D x - 1) := by
  have eq : (S.filter (fun x => D x = 1)).card =
      ∑ x ∈ S, if D x = 1 then (1 : ℕ) else 0 := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  rw [eq, ← sum_add_distrib]
  apply sum_le_sum
  intro x _
  by_cases h : D x = 1
  · simp [h]
  · simp only [ite_eq_right h, zero_add]
    by_cases hz : D x = 0
    · simp [hz]
    · exact Nat.le_mul_of_pos_right _ (by omega)

/-- Simultaneous choices on distant seams do not create extra restrictions
    if each triple meets at most one modified coordinate. -/
theorem combine {α : Type*} (E : ℕ → α → α → α → Prop)
    (f g : ℕ → α) (A : ℕ → Prop)
    (old : ∀ i, E i (f i) (f (i+1)) (f (i+2)))
    (same : ∀ i, ¬ A i → g i = f i)
    (sep : ∀ i j, A i → A j → i ≤ j + 2 → j ≤ i + 2 → i = j)
    (new : ∀ i j, i ≤ j → j ≤ i+2 → A j →
       let h := Function.update f j (g j)
       E i (h i) (h (i+1)) (h (i+2))) :
    ∀ i, E i (g i) (g (i+1)) (g (i+2)) := by
  intro i
  by_cases h : ∃ j, i ≤ j ∧ j ≤ i+2 ∧ A j
  · obtain ⟨j,hj,hk,ha⟩ := h
    have hh (t : ℕ) (ht : i ≤ t) (hu : t ≤ i+2) :
        g t = Function.update f j (g j) t := by
      by_cases he : t = j
      · simp [he]
      have hn : ¬A t := fun hc => he (sep t j hc ha (by omega) (by omega))
      rw [Function.update_of_ne he, same t hn]
    rw [hh i (by omega) (by omega), hh (i+1) (by omega) (by omega),
        hh (i+2) (by omega) (by omega)]
    exact new i j hj hk ha
  · push Not at h
    rw [same i (h _ (by omega) (by omega)), same (i+1) (h _ (by omega) (by omega)),
        same (i+2) (h _ (by omega) (by omega))]
    exact old i

#print axioms loss
#print axioms uniqueMass
#print axioms combine
end
end CurvatureSwitchable
