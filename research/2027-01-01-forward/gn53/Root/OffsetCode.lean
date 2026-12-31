import AggregateBins
namespace GN53.Slots.High
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

def offsetStarts (A U : Finset ℕ) (b D : ℕ) :=
  (range D).filter fun x => ∀ u ∈ U, b+x+u ∈ A
def Uniform (A : Finset ℕ) (b D t W : ℕ) : Prop :=
  ∀ U : Finset ℕ, U.card = t → 0 ∈ U → (∀ u ∈ U, u ≤ D) →
    (offsetStarts A U b D).card ≤ W
def steps (D M : ℕ) := (range (D/M+1)).image fun i => M*i
def pattern (D M s : ℕ) :=
  (disjointPairs (steps D M) s).filter fun w => 0 ∈ w.1 ∪ w.2
def restore (w : Finset ℕ × Finset ℕ) :=
  (insert 0 w.1, insert (total w.1 - total w.2) w.2)

lemma pattern_code {S T U : Finset ℕ} {s : ℕ} (hs : 1 ≤ s)
    (hsu : S ⊆ U) (htu : T ⊆ U) (hsc : S.card=s) (htc : T.card=s)
    (h0 : 0 ∈ S) (he : total S = total T) :
    (S,T) ∈ ((U.powersetCard (s-1)) ×ˢ (U.powersetCard (s-1))).image restore := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<T.card by omega)
  have hh0 : total (S.erase 0) = total S := by
    simpa [total] using add_sum_erase S (fun i => i) h0
  have hhx : x + total (T.erase x) = total T := add_sum_erase T (fun i => i) hx
  refine mem_image.mpr ⟨(S.erase 0,T.erase x),mem_product.mpr ⟨?_,?_⟩,?_⟩
  · exact mem_powersetCard.mpr ⟨(erase_subset _ _).trans hsu,by rw [card_erase_of_mem h0,hsc]⟩
  · exact mem_powersetCard.mpr ⟨(erase_subset _ _).trans htu,by rw [card_erase_of_mem hx,htc]⟩
  · simp only [restore,show total (S.erase 0)-total (T.erase x)=x by omega,
      insert_erase h0,insert_erase hx]

theorem pattern_count (D M : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    (pattern D M s).card ≤ 2*((D/M+1).choose (s-1))^2 := by
  let U := (steps D M).powersetCard (s-1)
  let A := (U ×ˢ U).image restore
  have hsub : pattern D M s ⊆ A ∪ A.image Prod.swap := by
    rintro ⟨S,T⟩ hw
    obtain ⟨hp,h0⟩ := mem_filter.mp hw
    obtain ⟨hst,_,he⟩ := mem_filter.mp hp
    obtain ⟨hs',ht'⟩ := mem_product.mp hst
    obtain ⟨hsu,hsc⟩ := mem_powersetCard.mp hs'
    obtain ⟨htu,htc⟩ := mem_powersetCard.mp ht'
    apply mem_union.mpr
    rcases mem_union.mp h0 with hz|hz
    · exact Or.inl (pattern_code hs hsu htu hsc htc hz he)
    · exact Or.inr (mem_image.mpr ⟨(T,S),pattern_code hs htu hsu htc hsc hz he.symm,rfl⟩)
  have hc : U.card ≤ (D/M+1).choose (s-1) := by
    unfold U
    rw [card_powersetCard]
    exact Nat.choose_le_choose _ (card_image_le.trans (card_range _).le)
  have hh : A.card ≤ ((D/M+1).choose (s-1))^2 :=
    card_image_le.trans (by rw [card_product, sq]; exact Nat.mul_le_mul hc hc)
  rw [two_mul]
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add hh (card_image_le.trans hh)))

lemma step_mem {x y M D : ℕ} (_hm : 0 < M) (hl : x ≤ y) (h : y-x ≤ D)
    (he : x%M = y%M) : y-x ∈ steps D M := by
  have hdiv : M ∣ y-x := (Nat.modEq_iff_dvd' hl).mp he
  exact mem_image.mpr ⟨(y-x)/M,mem_range.mpr (Nat.lt_succ_of_le
    (Nat.div_le_div_right h)),Nat.mul_div_cancel' hdiv⟩

lemma step_bound {D M u : ℕ} (hu : u ∈ steps D M) : u ≤ D := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
  exact (Nat.mul_le_mul_left M (Nat.le_of_lt_succ (mem_range.mp hi))).trans (Nat.mul_div_le D M)

#print axioms pattern_count
end
end GN53.Slots.High

