import Window
import Triple10
namespace GN53.Slots
open Finset Filter Packets Packets.Three
open Barycenter.BV.Dynamic.Rich (P3)
open scoped Classical

def AlmostPrime (k n d : ℕ) (extra : (ℕ → ℕ) → Prop) : Prop :=
  ∃ t ∈ Icc 1 3, ∃ p : ℕ → ℕ,
    (∀ i < d, 5 ≤ p i ∧ p i < 2^k/2 ∧ 4*len k < p i ∧ p i ≤ 5*len k ∧
      P3 n (sieveLevel k) (p i) ∧ order n (p i) = t) ∧ extra p ∧ Universal k d p

theorem transfer_three :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, 2^k ≤ n → n < 2*2^k → Even n →
      ∀ d E, Selects k d E → AlmostPrime k n d E := by
  filter_upwards [long_supply,eventually_ge_atTop (2200:ℕ)] with k hs hk n hn hu he d E sel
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
  have ha : len k ≤ 150*(k+1)^2*(part t).card := by
    have h := hc.trans (Nat.mul_le_mul_left _ hh)
    linarith only [h,Nat.zero_le ((k+1)^2*(part t).card)]
  have hb : InBand k (part t) := by
    intro p hp
    obtain ⟨hl,hu',_⟩ := hA p (mem_filter.mp hp).1
    exact ⟨hl,by omega⟩
  obtain ⟨p,hp,hex,hgap⟩ := sel _ hb ha
  refine ⟨t,ht,p,?_,hex,hgap⟩
  intro i hi
  obtain ⟨hl,hu'⟩ := bounds hk hb (hp i hi)
  obtain ⟨hm',ht'⟩ := mem_filter.mp (hp i hi)
  obtain ⟨ha',hb',hc'⟩ := hA _ hm'
  exact ⟨hl,hu',ha',hb',hc',ht'⟩

theorem narrow_three :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, 2^k ≤ n → n < 2*2^k → Even n →
      AlmostPrime k n (depth k) (Narrow k) := by
  filter_upwards [transfer_three,eventually_ge_atTop (2200:ℕ)] with k h hk n hn hu he
  exact h n hn hu he _ _ (narrow_selects hk)
#print axioms narrow_three
end GN53.Slots
