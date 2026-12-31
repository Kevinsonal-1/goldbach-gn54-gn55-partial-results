import HighEnergy
/- The h-subset energy definition and Cauchy bridge are from the GN53
   second-term line (HighEnergy). No asymptotic sieve input is used here. -/
namespace GN53.Slots.High
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

def equalPairs (Q : Finset ℕ) (h : ℕ) :=
  ((Q.powersetCard h) ×ˢ (Q.powersetCard h)).filter fun w => total w.1 = total w.2

def disjointPairs (Q : Finset ℕ) (s : ℕ) :=
  ((Q.powersetCard s) ×ˢ (Q.powersetCard s)).filter fun w =>
    Disjoint w.1 w.2 ∧ total w.1 = total w.2

def disjointEnergy (Q : Finset ℕ) (s : ℕ) := (disjointPairs Q s).card

lemma energy_pairs (Q : Finset ℕ) (h : ℕ) :
    energy Q h = (equalPairs Q h).card := by
  have hh : Set.MapsTo (fun w : Finset ℕ × Finset ℕ => total w.1)
      (equalPairs Q h : Set (Finset ℕ × Finset ℕ)) (sums Q h : Set ℕ) :=
    fun _ hx => mem_image_of_mem _ (mem_product.mp (mem_filter.mp hx).1).1
  unfold energy
  rw [card_eq_sum_card_fiberwise hh]
  refine sum_congr rfl fun t _ => ?_
  let S := (Q.powersetCard h).filter fun w => total w = t
  have he : ((equalPairs Q h).filter fun w => total w.1 = t) = S ×ˢ S := by
    ext w
    simp only [equalPairs,S,mem_filter,mem_product]
    grind
  rw [he,card_product,sq]
  rfl

def rebuild (w : Finset ℕ × (Finset ℕ × Finset ℕ)) :=
  (w.1 ∪ w.2.1, w.1 ∪ w.2.2)

lemma energy_binomial (Q : Finset ℕ) (h : ℕ) :
    energy Q h ≤ ∑ s ∈ range (h+1), Q.card.choose (h-s)*disjointEnergy Q s := by
  let J (s : ℕ) := (Q.powersetCard (h-s)) ×ˢ (disjointPairs Q s)
  let A (s : ℕ) := (J s).image rebuild
  have hs : equalPairs Q h ⊆ (range (h+1)).biUnion A := by
    rintro ⟨x,y⟩ hw
    obtain ⟨hp,he⟩ := mem_filter.mp hw
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    obtain ⟨hxq,hxc⟩ := mem_powersetCard.mp hx
    obtain ⟨hyq,hyc⟩ := mem_powersetCard.mp hy
    change total x = total y at he
    change x ⊆ Q at hxq
    change y ⊆ Q at hyq
    change x.card = h at hxc
    change y.card = h at hyc
    let C := x ∩ y
    have hcx : C ⊆ x := inter_subset_left
    have hcy : C ⊆ y := inter_subset_right
    have hc : C.card ≤ h := (card_le_card hcx).trans hxc.le
    refine mem_biUnion.mpr ⟨h-C.card,mem_range.mpr (by omega),
      mem_image.mpr ⟨(C,x \ C,y \ C),mem_product.mpr ⟨?_,?_⟩,?_⟩⟩
    · exact mem_powersetCard.mpr ⟨hcx.trans hxq,(Nat.sub_sub_self hc).symm⟩
    · have hxx : (x \ C) ∈ Q.powersetCard (h-C.card) :=
        mem_powersetCard.mpr ⟨sdiff_subset.trans hxq,by rw [card_sdiff_of_subset hcx,hxc]⟩
      have hyy : (y \ C) ∈ Q.powersetCard (h-C.card) :=
        mem_powersetCard.mpr ⟨sdiff_subset.trans hyq,by rw [card_sdiff_of_subset hcy,hyc]⟩
      refine mem_filter.mpr ⟨mem_product.mpr ⟨hxx,hyy⟩,?_,?_⟩
      · exact disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp ha).2
          (mem_inter.mpr ⟨(mem_sdiff.mp ha).1,(mem_sdiff.mp hb).1⟩)
      · change total (x \ C) = total (y \ C)
        unfold total at he ⊢
        exact Nat.add_right_cancel ((sum_sdiff hcx (f:=fun i => i)).trans
          (he.trans (sum_sdiff hcy (f:=fun i => i)).symm))
    · exact Prod.ext (union_sdiff_of_subset hcx) (union_sdiff_of_subset hcy)
  rw [energy_pairs]
  refine le_trans ((card_le_card hs).trans card_biUnion_le) ?_
  refine sum_le_sum fun s _ => ?_
  exact card_image_le.trans_eq (by rw [show J s = _ from rfl]; simp [J,disjointEnergy])

theorem energy_split (Q : Finset ℕ) (h : ℕ) :
    energy Q h ≤ ∑ s ∈ range (h+1), Q.card^(h-s)*disjointEnergy Q s :=
  (energy_binomial Q h).trans (sum_le_sum fun _ _ => Nat.mul_le_mul_right _ (Nat.choose_le_pow _ _))

#print axioms energy_pairs
#print axioms energy_binomial
#print axioms energy_split
end
end GN53.Slots.High
