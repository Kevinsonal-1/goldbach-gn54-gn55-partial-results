import Bonus
import Pointwise
namespace GN53.Slots
open Finset Filter Packets Packets.Three
open scoped Classical

theorem bonus_three :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, 2^k ≤ n → n < 2*2^k → Even n →
      AlmostPrime k n (boosted 2 k) (fun _ => True) := by
  filter_upwards [long_supply,eventually_ge_atTop (2200:ℕ),high_enough 2]
    with k hs hk hheight n hn hu he
  obtain ⟨A,hA,hc⟩ := hs n hn hu he
  have hmap : ∀ p ∈ A, order n p ∈ Icc 1 3 := by
    intro p hp
    obtain ⟨_,_,_,h,_,hl⟩ := hA _ hp
    exact mem_Icc.mpr ⟨List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil _).mpr h),hl⟩
  let part := fun t => A.filter fun p => order n p = t
  obtain ⟨t,ht,hm⟩ := exists_max_image (Icc 1 3) (fun t => (part t).card)
    (show (Icc (1:ℕ) 3).Nonempty from ⟨1,by decide⟩)
  have hh : A.card ≤ 3*(part t).card := by
    rw [card_eq_sum_card_fiberwise (show Set.MapsTo (order n) (A : Set ℕ) (Icc 1 3 : Finset ℕ) from hmap)]
    exact (sum_le_sum hm).trans (by simp)
  have ha : len k ≤ 90*(k+1)^2*(part t).card := by
    have h := hc.trans (Nat.mul_le_mul_left _ hh)
    linarith only [h,Nat.zero_le ((k+1)^2*(part t).card)]
  have hb : InBand k (part t) := by
    intro p hp
    obtain ⟨hl,hu',_⟩ := hA p (mem_filter.mp hp).1
    exact ⟨hl,by omega⟩

  obtain ⟨_,_,p,hp,_,hg⟩ := improved_pool hk (by decide : 0<2) hheight (by decide) ha hb
    (fun x hx => (hA x (mem_filter.mp hx).1).2.2.1)
  refine ⟨t,ht,p,?_,trivial,hg⟩
  intro i hi
  obtain ⟨hl,hu'⟩ := bounds hk hb (hp i hi).1
  obtain ⟨hm',ht'⟩ := mem_filter.mp (hp i hi).1
  obtain ⟨ha',hb',hc'⟩ := hA _ hm'
  exact ⟨hl,hu',ha',hb',hc',ht'⟩
#print axioms bonus_three
end GN53.Slots
