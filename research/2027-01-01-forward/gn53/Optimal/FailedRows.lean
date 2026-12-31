import Comparison
import Bonus
import Retained
namespace GN53.Slots
open Finset Packets Packets.Chen
open scoped Classical
set_option maxHeartbeats 1300000

-- No analytical supply assumption: the set A can include every prime pair
-- in the long band, whether or not it is among the sifted pairs.
theorem failure_count {k n : ℕ} {A : Finset ℕ}
    (hk : 2200 ≤ k) (hn : 2^k ≤ n) (hf : ¬ GN53.target k n)
    (hb : InBand k A) (ha : ∀ x ∈ A, Nat.Prime x ∧ Nat.Prime (n-x)) :
    A.card ≤ (modulus k).totient*(3^(k/3)-1) ∧
      height k*A.card ≤ 4*k*(3^(k/3)-1) := by
  obtain ⟨hl,hu,ht⟩ := sparse_units hk
  have hc : A.card ≤ (modulus k).totient*(3^(k/3)-1) := by
    by_contra! h
    have := (sizes hk).1
    obtain ⟨_,_,p,hp,_,hg⟩ := units_select hk (by omega : 1 ≤ k/3) (by omega) hl.le
      (by omega) hb (fun x hx => (ha x hx).1) h
    apply hf
    refine ⟨p,?_,hg n hn⟩
    intro i hi
    have hx := (hp i hi).1
    exact ⟨(bounds hk hb hx).1,(bounds hk hb hx).2,ha _ hx⟩
  refine ⟨hc,(Nat.mul_le_mul_left _ hc).trans ?_⟩
  rw [←mul_assoc]
  exact Nat.mul_le_mul_right _ ht

-- At the stronger population threshold, a failure of even the original
-- length therefore leaves enough actual semiprimes for all the new slots.
theorem products_on_failure {k n : ℕ} (hk : 2200 ≤ k) (hn : 2^k ≤ n)
    (hf : ¬ GN53.target k n) (hh : 4000 ≤ height k)
    (hc : len k ≤ 128000*(k+1)^2*(keep k n).card) :
    2*(exacts k n).card < (keep k n).card ∧
    (keep k n).card < 2*(products k n).card ∧
    Unified k (boosted 4000 k) (modulus k) (products k n) := by
  have hA : InBand k (keep k n) := by
    intro x hx
    obtain ⟨hl,hr⟩ := mem_Ioc.mp (mem_filter.mp (mem_filter.mp hx).1).1
    exact ⟨hl,by omega⟩
  have hprime (x : ℕ) (hx : x ∈ keep k n) :=
    (mem_filter.mp (mem_filter.mp hx).1).2.1
  have he : InBand k (exacts k n) := fun x hx => hA _ (mem_filter.mp hx).1
  have hl := (failure_count hk hn hf he (fun x hx =>
    ⟨hprime x (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩)).1
  have hsize : k/3 ≤ boosted 4000 k := (covers_original_size hk).trans (Nat.le_add_right _ _)
  have h1 := hl.trans (Nat.mul_le_mul_left (modulus k).totient
    (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide : 0 < 3) hsize) 1))
  have h2 := improved_count (R:=2) hk (by decide : 0 < 4000) hh (by decide) hc
  have h3 := (Nat.mul_le_mul_left 2 h1).trans_lt h2
  have hsub : keep k n ⊆ exacts k n ∪ products k n := by
    intro p hp
    by_cases h : (n-p).Prime
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,h⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hp,split_keep hp h⟩)
  have h4 := (card_le_card hsub).trans (card_union_le _ _)
  obtain ⟨hu,hv,_⟩ := sparse_units hk
  obtain ⟨hd,hd'⟩ := boosted_bounds hk (by decide : 0 < 4000) hh
  have := (sizes hk).1
  refine ⟨h3,by omega,units_select hk (by omega) hd' hu.le (by omega) ?_ ?_ (by omega)⟩
  · exact fun x hx => hA _ (mem_filter.mp hx).1
  · exact fun x hx => hprime _ (mem_filter.mp hx).1
#print axioms failure_count
#print axioms products_on_failure
end GN53.Slots

