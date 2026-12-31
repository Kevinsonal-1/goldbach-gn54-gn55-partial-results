import OffsetCode
namespace GN53.Slots.High
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000

def baseShift (x : ℕ) (S : Finset ℕ) := S.image fun t => t-x
def raiseSet (x : ℕ) (S : Finset ℕ) := S.image fun t => x+t

lemma translated {x : ℕ} {S : Finset ℕ} (h : ∀ t ∈ S, x ≤ t) :
    raiseSet x (baseShift x S) = S ∧ (baseShift x S).card = S.card ∧
    total S = S.card*x + total (baseShift x S) := by
  have hi : Set.InjOn (fun t => t-x) (S:Set ℕ) := by
    intro u hu v hv he
    have := h _ hu
    have := h _ hv
    change u-x=v-x at he
    omega
  refine ⟨?_,card_image_of_injOn hi,?_⟩
  · unfold raiseSet baseShift
    rw [image_image]
    refine Eq.trans (b:=S.image id) (image_congr ?_) image_id
    intro t ht
    exact Nat.add_sub_of_le (h t ht)
  · unfold total baseShift
    rw [sum_image hi,← smul_eq_mul,← sum_const,← sum_add_distrib]
    exact sum_congr rfl fun t ht => (Nat.add_sub_of_le (h t ht)).symm

def rebuilt (M b : ℕ) (w : Finset ℕ × Finset ℕ) (i : ℕ) :
    (Σ _ : ℕ, Finset ℕ × Finset ℕ) :=
  ⟨(b+i)%M,raiseSet (b+i) w.1,raiseSet (b+i) w.2⟩

def family (A : Finset ℕ) (b D M : ℕ) (w : Finset ℕ × Finset ℕ) :=
  (offsetStarts A (w.1 ∪ w.2) b D).image (rebuilt M b w)

theorem cover_all {A : Finset ℕ} {M D b s : ℕ} (hm : 0<M) (hs : 0<s)
    (ha : ∀ t ∈ A, b ≤ t ∧ t < b+D) :
    ((range M).sigma fun j => disjointPairs (bucket A M j) s) ⊆
      (pattern D M s).biUnion (family A b D M) := by
  rintro ⟨j,S,T⟩ hst
  obtain ⟨_,hw⟩ := mem_sigma.mp hst
  obtain ⟨hp,hd,he⟩ := mem_filter.mp hw
  obtain ⟨hS,hT⟩ := mem_product.mp hp
  obtain ⟨hsa,hsc⟩ := mem_powersetCard.mp hS
  obtain ⟨hta,htc⟩ := mem_powersetCard.mp hT
  change S ⊆ bucket A M j at hsa
  change T ⊆ bucket A M j at hta
  change S.card = s at hsc
  change T.card = s at htc
  change Disjoint S T at hd
  change total S = total T at he
  have hu : S ∪ T ⊆ bucket A M j := union_subset hsa hta
  have hn : (S ∪ T).Nonempty :=
    (card_pos.mp (show 0<S.card by omega)).mono subset_union_left
  obtain ⟨x,hx,hmin⟩ := exists_min_image (S ∪ T) id hn
  change ∀ t ∈ S ∪ T, x ≤ t at hmin
  obtain ⟨hxa,hxm⟩ := mem_filter.mp (hu hx)
  have hxb := ha x hxa
  have hU : baseShift x (S ∪ T) = baseShift x S ∪ baseShift x T := image_union _ _
  have hu' : ∀ t ∈ baseShift x S ∪ baseShift x T, t ∈ steps D M ∧ x+t ∈ A := by
    rw [← hU]
    intro t ht
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
    obtain ⟨hya,hym⟩ := mem_filter.mp (hu hy)
    have := ha y hya
    exact ⟨step_mem hm (hmin y hy) (by omega) (hxm.trans hym.symm),
      by rwa [Nat.add_sub_of_le (hmin y hy)]⟩
  obtain ⟨hrS,hcs,hsum⟩ := translated (x:=x) (S:=S) (fun t ht => hmin t (mem_union_left _ ht))
  obtain ⟨hrT,hct,htum⟩ := translated (x:=x) (S:=T) (fun t ht => hmin t (mem_union_right _ ht))
  obtain ⟨_,hcu,_⟩ := translated hmin
  have hdis : Disjoint (baseShift x S) (baseShift x T) := by
    apply card_union_eq_card_add_card.mp
    rw [← hU,hcu,hcs,hct,card_union_of_disjoint hd]
  have hp' : (baseShift x S,baseShift x T) ∈ pattern D M s := by
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨?_,?_⟩,hdis,?_⟩,?_⟩
    · exact mem_powersetCard.mpr ⟨fun t ht => (hu' t (mem_union_left _ ht)).1,hcs.trans hsc⟩
    · exact mem_powersetCard.mpr ⟨fun t ht => (hu' t (mem_union_right _ ht)).1,hct.trans htc⟩
    · change total (baseShift x S) = total (baseShift x T)
      rw [hsc] at hsum
      rw [htc] at htum
      omega
    · rw [← hU]
      exact mem_image.mpr ⟨x,hx,Nat.sub_self _⟩
  have hbx : b+(x-b)=x := Nat.add_sub_of_le hxb.1
  refine mem_biUnion.mpr ⟨_,hp',mem_image.mpr ⟨x-b,?_,?_⟩⟩
  · exact mem_filter.mpr ⟨mem_range.mpr (by omega),fun t ht => by rw [hbx]; exact (hu' t ht).2⟩
  · simp only [rebuilt,hbx,hxm,hrS,hrT]

theorem moment_offsets {A : Finset ℕ} {M D b s W : ℕ} (hm : 0<M) (hs : 0<s)
    (ha : ∀ t ∈ A, b ≤ t ∧ t < b+D) (hw : Uniform A b D (2*s) W) :
    momentIn A M s ≤ 2*((D/M+1).choose (s-1))^2 * W := by
  unfold momentIn deviation disjointEnergy
  rw [← card_sigma]
  refine (card_le_card (cover_all hm hs ha)).trans (card_biUnion_le.trans ?_)
  refine (sum_le_sum (g:=fun _ => W) ?_).trans ?_
  · rintro ⟨S,T⟩ ht
    obtain ⟨hp,h0⟩ := mem_filter.mp ht
    obtain ⟨hst,hd,_⟩ := mem_filter.mp hp
    obtain ⟨hs',ht'⟩ := mem_product.mp hst
    obtain ⟨hsu,hsc⟩ := mem_powersetCard.mp hs'
    obtain ⟨htu,htc⟩ := mem_powersetCard.mp ht'
    change S.card = s at hsc
    change T.card = s at htc
    change Disjoint S T at hd
    exact card_image_le.trans (hw (S ∪ T)
      (by rw [card_union_of_disjoint hd,hsc,htc,two_mul]) h0
      (fun _ hu => step_bound ((union_subset hsu htu) hu)))
  · rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (pattern_count D M hs)

#print axioms moment_offsets
end
end GN53.Slots.High


