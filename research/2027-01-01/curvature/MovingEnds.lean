import Mathlib
namespace CurvatureMovingEnds
open Finset

/-- Two completions have common first and last two coordinates.
    Each changed coordinate spoils its own triple support. The first
    changed coordinate spoils two additional earlier supports. -/
def damaged (S : Finset ℕ) (m : ℕ) :=
  (range (m+2)).filter fun j => j ∈ S ∨ j+1 ∈ S ∨ j+2 ∈ S

theorem twoExtra (S : Finset ℕ) (m : ℕ) (hne : S.Nonempty)
    (hs : ∀ i ∈ S, 2 ≤ i ∧ i < m+2) :
    S.card+2 ≤ (damaged S m).card := by
  let u := S.min' hne
  have hm : u ∈ S := S.min'_mem hne
  obtain ⟨hu,hv⟩ := hs u hm
  have h1 : u-1 ∉ S := by
    intro h
    have : u ≤ u-1 := S.min'_le _ h
    omega
  have h2 : u-2 ∉ insert (u-1) S := by
    rw [mem_insert]
    rintro (h|h)
    · omega
    · have : u ≤ u-2 := S.min'_le _ h
      omega
  have sub : insert (u-2) (insert (u-1) S) ⊆ damaged S m := by
    intro i hi
    simp only [mem_insert] at hi
    simp only [damaged, mem_filter, mem_range]
    rcases hi with rfl | rfl | he
    · exact ⟨by omega, Or.inr (Or.inr (by rwa [Nat.sub_add_cancel hu]))⟩
    · exact ⟨by omega, Or.inr (Or.inl (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ u)]))⟩
    · exact ⟨(hs i he).2, Or.inl he⟩
  have hh := card_le_card sub
  rw [card_insert_of_notMem h2, card_insert_of_notMem h1] at hh
  exact hh

/-- With an unfilled gap, each changed arm coordinate is detected
    by its inward extension triple, and the two images are disjoint. -/
theorem arms (A B : Finset ℕ) {l g : ℕ}
    (ha : ∀ i ∈ A, 2 ≤ i ∧ i < l+2) (hb : ∀ j ∈ B, l+g+2 ≤ j) :
    ((A.image (fun i => i-2)) ∪ B).card = A.card + B.card := by
  have hd : Disjoint (A.image (fun i => i-2)) B := by
    rw [disjoint_left]
    intro x hx hx'
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have := ha i hi
    have := hb _ hx'
    omega
  rw [card_union_of_disjoint hd]
  have ht : Set.InjOn (fun i : ℕ => i-2) A := by
    intro i hi j hj hij
    have hi' := ha i hi
    have hj' := ha j hj
    change i-2=j-2 at hij
    omega
  rw [card_image_of_injOn ht]

/-- Once the initial velocity dominates the full displacement error,
    equal final positions force equal travel times. -/
theorem rigidTime (i j v u w : ℕ) (hu : u < v) (hw : w < v)
    (he : i*v+u = j*v+w) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · have h1 := Nat.mul_le_mul_right v (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at h1
    omega
  · exact h
  · have h1 := Nat.mul_le_mul_right v (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at h1
    omega

#print axioms twoExtra
#print axioms arms
#print axioms rigidTime
end CurvatureMovingEnds
