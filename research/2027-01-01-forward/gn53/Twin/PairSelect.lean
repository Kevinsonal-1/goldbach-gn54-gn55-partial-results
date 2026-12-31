import Admissible
import Retained
namespace GN53.Slots
open Finset Packets Packets.Chen
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000

def GoodPair (n m x : ℕ) : Prop :=
  x.Prime ∧ m < x ∧ x ≤ n ∧ ∀ l ∈ m.primeFactors, ¬ l ∣ n-x

lemma admiss_mem {n m x : ℕ} (hm : 0 < m) (hx : GoodPair n m x) :
    x%m ∈ admiss n m := by
  obtain ⟨hp,hl,hu,hq⟩ := hx
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hm),?_⟩
  intro l hi
  obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hi
  rw [Nat.mod_mod_of_dvd _ hd]
  have hne : x%l ≠ n%l := fun he => hq l hi ((Nat.modEq_iff_dvd' hu).mp he)
  have h0 : x%l ≠ 0 := by
    intro h
    have h1 := (hp.eq_one_or_self_of_dvd _ (Nat.dvd_of_mod_eq_zero h)).resolve_left hpr.ne_one
    have := Nat.le_of_dvd hm hd
    omega
  exact mem_erase.mpr ⟨hne,mem_erase.mpr ⟨h0,mem_range.mpr (Nat.mod_lt _ hpr.pos)⟩⟩

theorem pair_select {k d n m : ℕ} {A : Finset ℕ}
    (hk : 2200 ≤ k) (hd : 1 ≤ d) (hu : d ≤ k)
    (hm : k ≤ m) (hs : InBand k A) (hp : ∀ x ∈ A, GoodPair n m x)
    (hc : (admiss n m).card*(3^d-1) < A.card) : Unified k d m A := by
  have hf : ∀ x ∈ A, x%m ∈ admiss n m :=
    fun x hx => admiss_mem (by omega) (hp x hx)
  obtain ⟨v,_,hv⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (n:=3^d-1) hf hc
  let Q := A.filter fun x => x%m = v
  have hq : InBand k Q := fun x hx => hs x (mem_filter.mp hx).1
  have hbig : 3^d ≤ Q.card := by change 3^d-1 < Q.card at hv; omega
  have hD := (sizes hk).1
  obtain ⟨a,ha,p,hp',hdist,haff⟩ := cluster (by omega : 0 < len k) hd hq hbig
  have hr : ∀ i < d, p i % m = a % m :=
    fun i hi => (mem_filter.mp (hp' i hi)).2.trans (mem_filter.mp ha).2.symm
  exact ⟨a,(mem_filter.mp ha).1,p,fun i hi => ⟨(mem_filter.mp (hp' i hi)).1,hr i hi⟩,
    hdist,modulus_gap hm hk hu (hq _ ha).1 (fun i hi => (hq _ (hp' i hi)).2) hr hdist haff⟩

theorem retained_pair {k n d m : ℕ} (hk : 2200 ≤ k) (hd : 1 ≤ d)
    (hu : d ≤ k) (hm : k ≤ m) (hpair : ∀ x ∈ keep k n, GoodPair n m x)
    (hc : 2*((admiss n m).card*(3^d-1)) < (keep k n).card) : Retained k n d := by
  have hf : ∀ x ∈ keep k n, (fac n x).length ∈ Icc 1 2 := by
    intro x hx
    obtain ⟨hs,h2⟩ := mem_filter.mp hx
    have h1 := (mem_filter.mp hs).2.2.1
    exact mem_Icc.mpr ⟨List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil _).mpr h1),h2⟩
  obtain ⟨j,hj,hh⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (n:=(admiss n m).card*(3^d-1)) hf (by rw [show (Icc (1:ℕ) 2).card = 2 by decide]; exact hc)
  let A := (keep k n).filter fun x => (fac n x).length = j
  have hA (x : ℕ) (hx : x ∈ A) := mem_filter.mp (mem_filter.mp (mem_filter.mp hx).1).1
  have hb : InBand k A := by
    intro x hx
    obtain ⟨hl,hr⟩ := mem_Ioc.mp (hA _ hx).1
    exact ⟨hl,by omega⟩
  obtain ⟨_,_,p,hp,_,hg⟩ := pair_select hk hd hu hm hb (fun x hx => hpair x (mem_filter.mp hx).1) hh
  refine ⟨j,hj,p,?_,hg⟩
  intro i hi
  have hx := (hp i hi).1
  obtain ⟨h5,hN⟩ := bounds hk hb hx
  obtain ⟨hs,hpr,hq,hnd,hr⟩ := hA _ hx
  obtain ⟨hl,hu'⟩ := mem_Ioc.mp hs
  obtain ⟨hk',hj'⟩ := mem_filter.mp hx
  exact ⟨h5,hN,hl,hu',hpr,hq,hnd,hr,hj',or_iff_not_imp_left.mpr (split_keep hk')⟩


#print axioms pair_select
#print axioms retained_pair
end
end GN53.Slots
