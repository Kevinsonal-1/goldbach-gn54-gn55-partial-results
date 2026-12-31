import Mathlib
open Finset
namespace PeelCharge

def slot (a b : ℕ) : ℕ := if a ≤ b then 2*a else 2*b+1

theorem survives (a b h : ℕ) : 2*h ≤ slot a b ↔ h ≤ a ∧ h ≤ b := by
  unfold slot
  split <;> omega

theorem limit (a b : ℕ) : slot a b ≤ a+b := by
  unfold slot
  split <;> omega

theorem different {a b c d : ℕ} (h : a<c) (g : d<b) : slot a b ≠ slot c d := by
  unfold slot
  split <;> split <;> omega

variable {α ι : Type*}

def owner (L R : α → ℕ) (x y : α) : α :=
  if L x ≤ R y then x else y

def label (L R : α → ℕ) (v : α) : ℕ :=
  if L v < R v then 2*L v else 2*R v+1

theorem owner_label (L R : α → ℕ) {x y : α} (hl : L x < L y) (hr : R y < R x) :
    label L R (owner L R x y) = slot (L x) (R y) ∧
    (L (owner L R x y) < R (owner L R x y) ∨
      R (owner L R x y)+1 < L (owner L R x y)) := by
  by_cases h : L x ≤ R y
  · simp [owner,label,slot,h,show L x < R x by omega]
  · have : R y+1 < L y := by omega
    simp [owner,label,slot,h,this,show ¬ L y < R y by omega]

theorem image_bound (E : Finset ι) (a b : ι → ℕ) (t : ℕ) (p : ℕ → ι)
    (hp : ∀ i<t, p i ∈ E)
    (h : ∀ i j, i<j → j<t → a (p i)<a (p j) ∧ b (p j)<b (p i)) :
    t ≤ (E.image fun e => slot (a e) (b e)).card := by
  rw [← card_range t]
  apply card_le_card_of_injOn (fun i => slot (a (p i)) (b (p i)))
  · exact fun i hi => mem_image_of_mem _ (hp i (mem_range.mp hi))
  · intro i hi j hj he
    rcases lt_trichotomy i j with hij|hij|hij
    · obtain ⟨u,v⟩ := h i j hij (mem_range.mp hj)
      exact (different u v he).elim
    · exact hij
    · obtain ⟨u,v⟩ := h j i hij (mem_range.mp hi)
      exact (different u v he.symm).elim

theorem exact_support (E : Finset ι) (a b : ι → ℕ) (t : ℕ) (p : ℕ → ι)
    (hp : ∀ i<t, p i ∈ E)
    (h : ∀ i j, i<j → j<t → a (p i)<a (p j) ∧ b (p j)<b (p i))
    (bound : ∀ e ∈ E, a e + b e < t) :
    (E.image fun e => slot (a e) (b e)) = range t := by
  apply eq_of_subset_of_card_le
  · intro i hi
    obtain ⟨e,he,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (lt_of_le_of_lt (limit _ _) (bound e he))
  · rw [card_range]
    exact image_bound E a b t p hp h

theorem first_side (L R : α → ℕ) {x y : α} (h : R x = R y + 1) (hs : L x < R x) :
    owner L R x y = x := by
  simp [owner,show L x ≤ R y by omega]

theorem second_side (L R : α → ℕ) {x y : α} (h : L y = L x + 1)
    (hs : R y+1 < L y) : owner L R x y = y := by
  simp [owner,show ¬ L x ≤ R y by omega]

#print axioms survives
#print axioms limit
#print axioms different
#print axioms owner_label
#print axioms image_bound
#print axioms exact_support
#print axioms first_side
#print axioms second_side
end PeelCharge
