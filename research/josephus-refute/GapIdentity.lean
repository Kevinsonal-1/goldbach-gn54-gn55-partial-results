import Mathlib
open Finset
namespace GN54Gap

/-- Orient successful tree steps by the depth in the original presieved tree.
    Distinct steps, including parallel ones outside the forest, have distinct indices. -/
structure Oriented (F : Finset ℕ) (parent child depth tree : ℕ → ℕ) : Prop where
  fresh : Set.InjOn child (↑F : Set ℕ)
  up : ∀ i ∈ F, depth (parent i) < depth (child i)
  same : ∀ i ∈ F, tree (parent i) = tree (child i)

def seats (F : Finset ℕ) (p c : ℕ → ℕ) := F.image p ∪ F.image c
def roots (F : Finset ℕ) (p c : ℕ → ℕ) := seats F p c \ F.image c

variable {F : Finset ℕ} {p c d t : ℕ → ℕ}

theorem live_roots (h : Oriented F p c d t) :
    (roots F p c).image t = (seats F p c).image t := by
  refine Subset.antisymm (image_mono t sdiff_subset) ?_
  intro i hi
  obtain ⟨u,hu,hui⟩ := mem_image.mp hi
  let A := (seats F p c).filter fun v => t v = i
  have ha : A.Nonempty := ⟨u, mem_filter.mpr ⟨hu,hui⟩⟩
  obtain ⟨v,hv,hmin⟩ := exists_min_image A d ha
  obtain ⟨hs,ht⟩ := mem_filter.mp hv
  refine mem_image.mpr ⟨v,mem_sdiff.mpr ⟨hs,?_⟩,ht⟩
  intro hv'
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hv'
  have hj' : p j ∈ A := mem_filter.mpr
    ⟨mem_union_left _ (mem_image.mpr ⟨j,hj,rfl⟩), (h.same j hj).trans ht⟩
  exact (h.up j hj).not_ge (hmin _ hj')

/-- Extra successful steps are charged once to repeated seats, split trees,
    or the successful steps lying outside the tree part. -/
theorem exact_gap (h : Oriented F p c d t) (outside : ℕ) :
    F.card + outside =
      ((seats F p c).image t).card +
      (2*F.card - (seats F p c).card) +
      ((roots F p c).card - ((seats F p c).image t).card) + outside := by
  have hc : (F.image c).card = F.card := card_image_of_injOn h.fresh
  have hu : (seats F p c).card ≤ 2*F.card := by
    have h1 := card_union_le (F.image p) (F.image c)
    have h2 : (F.image p).card ≤ F.card := card_image_le
    unfold seats
    omega
  have hh : (F.image c) ⊆ seats F p c := subset_union_right
  have hs : (roots F p c).card = (seats F p c).card - (F.image c).card :=
    card_sdiff_of_subset hh
  have hr : ((seats F p c).image t).card ≤ (roots F p c).card := by
    rw [← live_roots h]
    exact card_image_le
  have := card_le_card hh
  omega

theorem tight_iff (h : Oriented F p c d t) (outside : ℕ) :
    F.card + outside = ((seats F p c).image t).card ↔
    (seats F p c).card = 2*F.card ∧
    (roots F p c).card = ((seats F p c).image t).card ∧ outside = 0 := by
  have hc : (F.image c).card = F.card := card_image_of_injOn h.fresh
  have hu : (seats F p c).card ≤ 2*F.card := by
    have h1 := card_union_le (F.image p) (F.image c)
    have h2 : (F.image p).card ≤ F.card := card_image_le
    unfold seats
    omega
  have hr : ((seats F p c).image t).card ≤ (roots F p c).card := by
    rw [← live_roots h]
    exact card_image_le
  have := exact_gap h outside
  omega

#print axioms live_roots
#print axioms exact_gap
#print axioms tight_iff
end GN54Gap

