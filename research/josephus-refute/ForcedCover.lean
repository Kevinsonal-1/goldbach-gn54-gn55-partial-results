import Mathlib
open Finset
namespace RestrictedCover
variable (a b : ℕ → ℕ) (E B : Finset ℕ)

def failed := E.filter fun c => a c ∈ B ∨ b c ∈ B
def forced := ((E.filter fun c => a c ∈ B ∧ b c ∉ B).image a) ∪
   ((E.filter fun c => b c ∈ B ∧ a c ∉ B).image b)
def residual := (failed a b E B).filter fun c =>
   a c ∉ forced a b E B ∧ b c ∉ forced a b E B
def covers (left right : ℕ → ℕ) (steps chosen : Finset ℕ) :=
  ∀ c ∈ steps, left c ∈ chosen ∨ right c ∈ chosen

theorem forced_sub : forced a b E B ⊆ B := by
  intro v hv
  rcases mem_union.mp hv with h | h
  · obtain ⟨c,hc,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp hc).2.1
  · obtain ⟨c,hc,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp hc).2.1

theorem inside {c : ℕ} (hc : c ∈ residual a b E B) :
    a c ∈ B \ forced a b E B ∧ b c ∈ B \ forced a b E B := by
  obtain ⟨hf,ha,hb⟩ := mem_filter.mp hc
  obtain ⟨he,h⟩ := mem_filter.mp hf
  constructor
  · refine mem_sdiff.mpr ⟨?_,ha⟩
    by_contra hn
    exact hb (mem_union_right _ (mem_image_of_mem b
      (mem_filter.mpr ⟨he,h.resolve_left hn,hn⟩)))
  · refine mem_sdiff.mpr ⟨?_,hb⟩
    by_contra hn
    exact ha (mem_union_left _ (mem_image_of_mem a
      (mem_filter.mpr ⟨he,h.resolve_right hn,hn⟩)))

theorem split {C : Finset ℕ} (hc : C ⊆ B) :
    covers a b (failed a b E B) C ↔ forced a b E B ⊆ C ∧
      covers a b (residual a b E B) (C \ forced a b E B) := by
  constructor
  · intro h
    constructor
    · intro v hv
      rcases mem_union.mp hv with h' | h'
      · obtain ⟨c,he,rfl⟩ := mem_image.mp h'
        obtain ⟨he,ha,hb⟩ := mem_filter.mp he
        exact (h c (mem_filter.mpr ⟨he,Or.inl ha⟩)).resolve_right (fun x => hb (hc x))
      · obtain ⟨c,he,rfl⟩ := mem_image.mp h'
        obtain ⟨he,hb,ha⟩ := mem_filter.mp he
        exact (h c (mem_filter.mpr ⟨he,Or.inr hb⟩)).resolve_left (fun x => ha (hc x))
    · intro c hh
      obtain ⟨he,ha,hb⟩ := mem_filter.mp hh
      exact (h c he).imp (fun x => mem_sdiff.mpr ⟨x,ha⟩) (fun x => mem_sdiff.mpr ⟨x,hb⟩)
  · rintro ⟨hf,hr⟩ c he
    by_cases ha : a c ∈ forced a b E B
    · exact Or.inl (hf ha)
    by_cases hb : b c ∈ forced a b E B
    · exact Or.inr (hf hb)
    exact (hr c (mem_filter.mpr ⟨he,ha,hb⟩)).imp
      (fun x => (mem_sdiff.mp x).1) (fun x => (mem_sdiff.mp x).1)

/-- The remaining ordinary cover may be arbitrary. Only its intersection with B is needed. -/
theorem budget (limit : ℕ) :
    (∃ C ⊆ B, covers a b (failed a b E B) C ∧ C.card ≤ limit) ↔
    ∃ D : Finset ℕ, covers a b (residual a b E B) D ∧
      (forced a b E B).card + D.card ≤ limit := by
  constructor
  · rintro ⟨C,hc,h,hb⟩
    obtain ⟨hs,hd⟩ := (split a b E B hc).mp h
    refine ⟨_,hd,?_⟩
    rwa [add_comm,card_sdiff_add_card_eq_card hs]
  · rintro ⟨D,hd,hb⟩
    let C := forced a b E B ∪ (D ∩ B)
    have hc : C ⊆ B := union_subset (forced_sub a b E B) inter_subset_right
    refine ⟨C,hc,(split a b E B hc).mpr ⟨subset_union_left,?_⟩,?_⟩
    · intro c he
      obtain ⟨ha,hb'⟩ := inside a b E B he
      have aux {v : ℕ} (hv : v ∈ B \ forced a b E B) (ht : v ∈ D) :
          v ∈ C \ forced a b E B := by
        obtain ⟨hx,hy⟩ := mem_sdiff.mp hv
        exact mem_sdiff.mpr ⟨mem_union_right _ (mem_inter.mpr ⟨ht,hx⟩),hy⟩
      exact (hd c he).imp (aux ha) (aux hb')
    · exact (card_union_le _ _).trans ((Nat.add_le_add_left (card_le_card inter_subset_left) _).trans hb)

#print axioms budget
end RestrictedCover
