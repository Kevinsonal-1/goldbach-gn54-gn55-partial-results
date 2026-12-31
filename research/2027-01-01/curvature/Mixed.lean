import Mathlib

namespace CurvatureMixed
open Finset
open scoped Classical
noncomputable section
variable {α ι : Type*}

/-- One parameter realizes every required lower bound, given joint moments
    and the moments obtained by removing one family at a time. -/
theorem simultaneous (S : Finset α) (I : Finset ι)
    (N : α → ι → ℝ) (B : ι → ℝ)
    (hN : ∀ x ∈ S, ∀ i ∈ I, 0 ≤ N x i) (hB : ∀ i ∈ I, 0 ≤ B i)
    (gap : (∑ i ∈ I, B i * ∑ x ∈ S, ∏ j ∈ I.erase i, N x j)
        < ∑ x ∈ S, ∏ j ∈ I, N x j) :
    ∃ x ∈ S, ∀ i ∈ I, B i ≤ N x i := by
  by_contra! h
  apply (not_le_of_gt gap)
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := I)]
  apply sum_le_sum
  intro x hx
  obtain ⟨i, hi, hlt⟩ := h x hx
  have hp (l : ι) : 0 ≤ ∏ j ∈ I.erase l, N x j :=
    prod_nonneg fun j hj => hN x hx j (mem_of_mem_erase hj)
  rw [← Finset.mul_prod_erase I (N x) hi]
  refine (mul_le_mul_of_nonneg_right hlt.le (hp i)).trans ?_
  exact single_le_sum (f := fun l => B l * ∏ j ∈ I.erase l, N x j)
    (fun l hl => mul_nonneg (hB l hl) (hp l)) hi

/-- Simultaneous occurrence counts are moments on different slots. -/
theorem countMoment {σ : Type*} (S : Finset α) (I : Finset ι)
    (slot : ι → Finset σ) (w : α → ι → σ → ℝ) :
    (∑ x ∈ S, ∏ i ∈ I, ∑ s ∈ slot i, w x i s) =
      ∑ f ∈ I.pi slot, ∑ x ∈ S, ∏ i ∈ I.attach, w x i.val (f i.val i.property) := by
  rw [sum_comm (s := I.pi slot)]
  apply sum_congr rfl
  intro x _
  exact prod_sum I slot (w x)

/-- An arbitrary subset of a run loses two initial positions before
    a fully repeated curvature can occur. -/
theorem tripleCost (S T : Finset ℕ)
    (h : ∀ i ∈ T, i ∈ S ∧ i+1 ∈ S ∧ i+2 ∈ S) :
    T.card ≤ S.card - 2 := by
  by_cases he : T.Nonempty
  · let a := T.max' he
    have ha : a ∈ T := T.max'_mem he
    have hb : a+1 ∉ T := fun hb => (Nat.not_succ_le_self a) (T.le_max' _ hb)
    have hc : a+2 ∉ insert (a+1) T := by
      rw [mem_insert]
      rintro (h1|h2)
      · omega
      · have : a+2 ≤ a := T.le_max' _ h2
        omega
    have hs : insert (a+2) (insert (a+1) T) ⊆ S := by
      intro i hi
      simp only [mem_insert] at hi
      rcases hi with rfl | rfl | ht
      · exact (h a ha).2.2
      · exact (h a ha).2.1
      · exact (h _ ht).1
    have ht := card_le_card hs
    rw [card_insert_of_notMem hc, card_insert_of_notMem hb] at ht
    omega
  · simp [not_nonempty_iff_eq_empty.mp he]

#print axioms simultaneous
#print axioms countMoment
#print axioms tripleCost
end
end CurvatureMixed
