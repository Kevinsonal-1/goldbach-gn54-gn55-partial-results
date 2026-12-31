import Mathlib

namespace TripleLoss
open Finset
open scoped Classical
noncomputable section

variable {ι α β : Type*}

def degree (E : Finset ι) (f : ι → α) (x : α) := (E.filter fun e => f e = x).card
def others (E : Finset ι) (f : ι → α) (e : ι) :=
  (E.filter fun u => f u = f e).erase e
def forks (E : Finset ι) (f : ι → α) := ∑ e ∈ E, (others E f e).card

theorem account (E : Finset ι) (f : ι → α) (A : Finset α)
    (hm : ∀ e ∈ E, f e ∈ A) :
    (∑ x ∈ A, (degree E f x)^2) = E.card + forks E f := by
  have hf := sum_fiberwise_of_maps_to' hm (degree E f)
  have he : (∑ x ∈ A, (degree E f x)^2) = ∑ e ∈ E, degree E f (f e) := by
    rw [← hf]
    apply sum_congr rfl
    intro x _
    rw [sum_const,smul_eq_mul,sq]
    rfl
  rw [he, forks]
  have hone : E.card = ∑ _e ∈ E, (1:ℕ) := by simp
  rw [hone,← sum_add_distrib]
  apply sum_congr rfl
  intro e he'
  unfold degree others
  rw [card_erase_of_mem (show e ∈ (E.filter fun u => f u=f e) from mem_filter.mpr ⟨he',rfl⟩)]
  have hpos := card_pos.mpr (show (E.filter fun u => f u=f e).Nonempty from
    ⟨e,mem_filter.mpr ⟨he',rfl⟩⟩)
  omega

theorem capacity (E : Finset ι) (f : ι → α) (A : Finset α)
    (hm : ∀ e ∈ E, f e ∈ A) :
    E.card^2 ≤ A.card * (E.card + forks E f) := by
  have hh := sum_mul_sq_le_sq_mul_sq A (fun _ => (1:ℕ)) (degree E f)
  have hc : E.card = ∑ x ∈ A, degree E f x := card_eq_sum_card_fiberwise hm
  rw [account E f A hm] at hh
  simpa only [one_mul, one_pow, sum_const,smul_eq_mul,mul_one,← hc] using hh

def assign (f : ι → α) (g : ι → β) (A : Finset α) (e : ι) : α ⊕ β :=
  if f e ∈ A then Sum.inl (f e) else Sum.inr (g e)

theorem other_spec {E : Finset ι} {f : ι → α} {e u : ι} (h : u ∈ others E f e) :
    u ≠ e ∧ u ∈ E ∧ f u = f e := by
  simpa [others] using h

theorem no_repeat (E : Finset ι) (f : ι → α) (g : ι → β) (A : Finset α) :
    forks E (assign f g A) ≤ forks E f + forks E g := by
  unfold forks
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro e _
  have sub : others E (assign f g A) e ⊆ others E f e ∪ others E g e := by
    intro u hu
    obtain ⟨hne,hm,he⟩ := other_spec hu
    have hor : f u = f e ∨ g u = g e := by
      unfold assign at he
      split at he <;> split at he <;> simp_all
    rw [mem_union]
    exact hor.imp (fun h' => mem_erase.mpr ⟨hne,mem_filter.mpr ⟨hm,h'⟩⟩)
      (fun h' => mem_erase.mpr ⟨hne,mem_filter.mpr ⟨hm,h'⟩⟩)
  exact (card_le_card sub).trans (card_union_le _ _)

theorem barrier (E : Finset ι) (f : ι → α) (g : ι → β) (A : Finset α) (B : Finset β)
    (h : ∀ e ∈ E, f e ∈ A ∨ g e ∈ B) :
    E.card^2 ≤ (A.card+B.card) * (E.card + forks E f + forks E g) := by
  have hm : ∀ e ∈ E, assign f g A e ∈ A.disjSum B := by
    intro e he
    by_cases ha : f e ∈ A
    · simp [assign,ha]
    · simp [assign,ha,(h e he).resolve_left ha]
  have b := capacity E _ _ hm
  rw [card_disjSum] at b
  rw [Nat.add_assoc E.card]
  exact b.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left (no_repeat E f g A) _))

theorem test_position (E : Finset ι) (f : ι → α) (g : ι → β)
    (left : α → ℕ) (right : β → ℕ) (j q : ℕ)
    (h : ∀ e ∈ E, left (f e) + right (g e) < q) :
    E.card^2 ≤ (((E.image f).filter fun x => left x < j).card +
      ((E.image g).filter fun y => right y < q-j).card) *
      (E.card + forks E f + forks E g) := by
  apply barrier E f g
  intro e he
  by_cases hj : left (f e) < j
  · exact .inl (mem_filter.mpr ⟨mem_image_of_mem f he,hj⟩)
  · have := h e he
    exact .inr (mem_filter.mpr ⟨mem_image_of_mem g he,by omega⟩)

theorem thin_matching (M : Finset ι) (f : ι → α) (g : ι → β)
    (hf : Set.InjOn f (↑M : Set ι)) (hg : Set.InjOn g (↑M : Set ι))
    (A : Finset α) (B : Finset β)
    (h : ∀ e ∈ M, f e ∈ A ∨ g e ∈ B) : M.card ≤ A.card+B.card := by
  let L := M.filter fun e => f e ∈ A
  let R := M.filter fun e => g e ∈ B
  have hs : M ⊆ L ∪ R := by
    intro e he
    exact mem_union.mpr ((h e he).imp (fun a => mem_filter.mpr ⟨he,a⟩)
      (fun b => mem_filter.mpr ⟨he,b⟩))
  have l : L.card ≤ A.card := card_le_card_of_injOn f
    (fun _ he => (mem_filter.mp he).2) (hf.mono (by exact_mod_cast filter_subset _ _))
  have r : R.card ≤ B.card := card_le_card_of_injOn g
    (fun _ he => (mem_filter.mp he).2) (hg.mono (by exact_mod_cast filter_subset _ _))
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add l r))

#print axioms account
#print axioms capacity
#print axioms no_repeat
#print axioms barrier
#print axioms test_position
#print axioms thin_matching
end
end TripleLoss
