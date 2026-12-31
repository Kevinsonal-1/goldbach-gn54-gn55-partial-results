import ReplaceOne
namespace GN53.Slots
open Finset Packets Radial
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

theorem refresh {k n z a t : ℕ} {Q : Finset ℕ} {p v : ℕ → ℕ}
    (hz : 3≤z) (clean : ∀ y∈Q, Fresh.clean n z y) (ha : a ∈ Q) (ht : t<k)
    (hl : ∀ i<t, Level (shift a (p i)) (v i))
    (hv : ∀ i<t, ∀ j<t, v i = v j → i = j)
    (hh : ∀ i<t, 2*k*n < (room Q k (v i) (p i)).card*(3^(v i)*z)) :
    ∃ g : ℕ → ℕ, (∀ i<t, g i ∈ room Q k (v i) (p i) ∧ Nat.Coprime (n-a) (n-g i)) ∧
      ∀ i<t, ∀ j<t, i ≠ j → Nat.Coprime (n-g i) (n-g j) := by
  suffices ∀ S ⊆ range t, ∃ g : ℕ → ℕ,
      (∀ i ∈ S, g i ∈ room Q k (v i) (p i) ∧ Nat.Coprime (n-a) (n-g i)) ∧
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Nat.Coprime (n-g i) (n-g j) by
    simpa only [mem_range] using this (range t) (Subset.refl _)
  intro S
  induction S using Finset.induction_on_min_value v with
  | empty => exact fun _ => ⟨id,by simp,by simp⟩
  | insert i S hne hmin ih =>
    intro hsub
    have hi := mem_range.mp (hsub (mem_insert_self _ _))
    have hs : S ⊆ range t := (subset_insert _ _).trans hsub
    have hs' (j : ℕ) (hj : j ∈ S) := mem_range.mp (hs hj)
    obtain ⟨g,hg,hgg⟩ := ih hs
    let T := insert a (S.image g)
    have hT : T ⊆ Q := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx'
      · exact ha
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx'
      exact (mem_filter.mp (hg j hj).1).1
    have htc : T.card ≤ k := by
      have h1 := card_insert_le a (S.image g)
      have h2 : (S.image g).card ≤ t := card_image_le.trans ((card_le_card hs).trans_eq (card_range t))
      unfold T
      omega
    have hmod : ∀ u∈T, u%3^(v i+1) = a%3^(v i+1) := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx'
      · rfl
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx'
      have hlt : v i < v j := lt_of_le_of_ne (hmin j hj)
        (fun he => hne (hv i hi j (hs' j hj) he ▸ hj))
      exact (level_mod _ _ _).mpr (dvd_trans (pow_dvd_pow _ hlt)
        (room_level (hl _ (hs' j hj)) (hg j hj).1).1)
    obtain ⟨y,hy,hy'⟩ := replace_one hz clean (hl i hi) hT htc hmod (hh i hi)
    have he (j : ℕ) (hj : j ∈ S) : j ≠ i := by rintro rfl; contradiction
    have hcop (j : ℕ) (hj : j ∈ S) :=
      hy' (g j) (mem_insert_of_mem (mem_image_of_mem _ hj))
    refine ⟨Function.update g i y,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj'
      · rw [Function.update_self]
        exact ⟨hy,hy' _ (mem_insert_self _ _)⟩
      rw [Function.update_of_ne (he _ hj')]
      exact hg _ hj'
    intro u hu w hw hne'
    rcases mem_insert.mp hu with rfl | hu'
    · have hw' := (mem_insert.mp hw).resolve_left (Ne.symm hne')
      rw [Function.update_self,Function.update_of_ne (he _ hw')]
      exact (hcop _ hw').symm
    rw [Function.update_of_ne (he _ hu')]
    rcases mem_insert.mp hw with rfl | hw'
    · rw [Function.update_self]
      exact hcop _ hu'
    rw [Function.update_of_ne (he _ hw')]
    exact hgg _ hu' _ hw' hne'
#print axioms refresh
end
end GN53.Slots
