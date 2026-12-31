import OffsetCode
namespace GN53.Slots.High
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

abbrev SlotPair := Σ _ : ℕ, ℕ × ℕ
def upPair (M b d i : ℕ) : SlotPair := ⟨(b+i)%M,b+i,b+i+d⟩
def swapPair (t : SlotPair) : SlotPair := ⟨t.1,t.2.2,t.2.1⟩
def upSet (A : Finset ℕ) (M b D : ℕ) :=
  ((steps D M).erase 0).biUnion fun d =>
    (offsetStarts A {0,d} b D).image (upPair M b d)

lemma up_cover {A : Finset ℕ} {M D b x y j : ℕ} (hm : 0<M)
    (ha : ∀ t ∈ A, b ≤ t ∧ t < b+D)
    (hx : x ∈ bucket A M j) (hy : y ∈ bucket A M j) (hlt : x < y) :
    (⟨j,x,y⟩:SlotPair) ∈ upSet A M b D := by
  obtain ⟨hx,hxm⟩ := mem_filter.mp hx
  obtain ⟨hy,hym⟩ := mem_filter.mp hy
  have h₁ := ha _ hx
  have h₂ := ha _ hy
  have hb : b+(x-b)=x := Nat.add_sub_of_le h₁.1
  refine mem_biUnion.mpr ⟨y-x,mem_erase.mpr ⟨by omega,
      step_mem hm hlt.le (by omega) (hxm.trans hym.symm)⟩,mem_image.mpr ⟨x-b,?_,?_⟩⟩
  · refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
    intro t ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl
    · simpa only [hb,add_zero] using hx
    · rw [hb,Nat.add_sub_of_le hlt.le]
      exact hy
  · simp only [upPair,hb,hxm,Nat.add_sub_of_le hlt.le]

theorem pair_offsets {A : Finset ℕ} {M D b W : ℕ} (hm : 0<M)
    (ha : ∀ t ∈ A, b ≤ t ∧ t < b+D) (hw : Uniform A b D 2 W) :
    pairsIn A M ≤ 2*(D/M+1)*W := by
  let P := upSet A M b D
  have hsub : ((range M).sigma fun j => (bucket A M j).offDiag) ⊆ P ∪ P.image swapPair := by
    rintro ⟨j,x,y⟩ hxy
    obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp (mem_sigma.mp hxy).2
    change x ≠ y at hne
    rcases lt_or_gt_of_ne hne with h|h
    · exact mem_union_left _ (up_cover hm ha hx hy h)
    · exact mem_union_right _ (mem_image.mpr ⟨⟨j,y,x⟩,up_cover hm ha hy hx h,rfl⟩)
  have hc : P.card ≤ (D/M+1)*W := by
    refine card_biUnion_le.trans ((sum_le_sum (g:=fun _ => W) ?_).trans ?_)
    · intro d hd
      obtain ⟨hn,hs⟩ := mem_erase.mp hd
      refine card_image_le.trans (hw {0,d} ?_ (by simp) ?_)
      · simp [Ne.symm hn]
      · intro u hu
        simp only [mem_insert,mem_singleton] at hu
        rcases hu with rfl|rfl
        · exact Nat.zero_le _
        · exact step_bound hs
    · rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ ((card_le_card (erase_subset _ _)).trans
        (card_image_le.trans (card_range _).le))
  have he : pairsIn A M = ((range M).sigma fun j => (bucket A M j).offDiag).card := by
    simp only [pairsIn,offdiag,card_sigma,offDiag_card,Nat.mul_sub,mul_one]
  rw [he,mul_assoc,two_mul]
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add hc (card_image_le.trans hc)))

#print axioms pair_offsets
end
end GN53.Slots.High
