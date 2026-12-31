import Piles11
namespace GN53.Packets.Three.Labels
open Finset Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

def Group (k n a : ℕ) (P : Finset ℕ) : Prop :=
  sieveLevel k < a ∧ a ≤ cap k ∧ 2*((k+1)*limit k) < P.card ∧ Bundle k n P ∧
  ∀ p ∈ P, Valid k n p ∧ tag k n p = a ∧ a ∣ n-p ∧ Shape k n p a

def ProductGroup (k n : ℕ) : Prop :=
  ∃ P : Finset ℕ, (k+1)*limit k < P.card ∧ Bundle k n P ∧
    ∀ p∈P, Valid k n p ∧ order n p = 2

lemma zeros {k n : ℕ} {A : Finset ℕ} (hk : 30000 ≤ k) (hn : 2^k ≤ n)
    (hu : n < 2*2^k) (ha : ∀ p∈A, Valid k n p) (h0 : 0 ∈ richKeys k n A) :
    target k n ∨ ProductGroup k n := by
  let Q := pile k n A 0
  have hQ : 2*((k+1)*limit k) < Q.card := (mem_filter.mp h0).2
  have spec (p : ℕ) (hp : p ∈ Q) : Valid k n p ∧ order n p ≤ 2 := by
    obtain ⟨hv,hs⟩ := pile_spec hk hu ha hp
    exact ⟨hv,(hs.resolve_right (by rintro ⟨h,_⟩;omega)).2⟩
  let P := Q.filter fun p => (n-p).Prime
  by_cases h : (k+1)*limit k < P.card
  · obtain ⟨p,hp,hgap⟩ := bundle (P:=P) hk (fun i hi => (spec _ (mem_filter.mp hi).1).1) h
    left
    refine ⟨p,?_,hgap n hn⟩
    intro j hj
    obtain ⟨h₁,h₂,h₃,_,_,h₄,_⟩ := hp j hj
    exact ⟨h₂,h₃,h₄,(mem_filter.mp h₁).2⟩
  right
  have hs : Q ⊆ P ∪ (Q \ P) := by
    intro p hp
    by_cases h' : p∈P
    · exact mem_union_left _ h'
    exact mem_union_right _ (mem_sdiff.mpr ⟨hp,h'⟩)
  have hh : (k+1)*limit k < (Q \ P).card := by
    have := (card_le_card hs).trans (card_union_le _ _)
    omega
  refine ⟨Q \ P,hh,bundle hk (fun p hp => (spec p (mem_sdiff.mp hp).1).1) hh,?_⟩
  intro p hp
  obtain ⟨hq,hne⟩ := mem_sdiff.mp hp
  obtain ⟨hv,ht⟩ := spec _ hq
  have hgt := hv.2.2.2.1
  have hpos : 0 < order n p := List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil _).mpr hgt)
  have hbad : order n p ≠ 1 := fun h' => hne (mem_filter.mpr ⟨hq,(exact_one hgt).mp h'⟩)
  exact ⟨hv,by omega⟩

theorem alternatives :
    ∃ K : ℕ, 30000 ≤ K ∧ ∀ k ≥ K, ∀ n : ℕ, 2^k ≤ n → n < 2*2^k → Even n →
      target k n ∨ ProductGroup k n ∨
        ∃ R : Finset ℕ, ∃ P : ℕ → Finset ℕ,
          sieveLevel k ≤ 120*(k+1)^2*R.card ∧
          (∀ a∈R, Group k n a (P a)) ∧
          ∀ a∈R, ∀ b∈R, a ≠ b → Disjoint (P a) (P b) := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp long_supply
  refine ⟨max 30000 K,le_max_left _ _,?_⟩
  intro k hk n hn hu he
  have hlarge : 30000 ≤ k := by omega
  obtain ⟨A,hA,hc⟩ := hK k (by omega) n hn hu he
  by_cases hzero : 0 ∈ richKeys k n A
  · exact (zeros hlarge hn hu hA hzero).imp_right Or.inl
  right;right
  refine ⟨richKeys k n A,pile k n A,many_keys hlarge hu hA hc hzero,?_,?_⟩
  · intro a ha
    have hne : a ≠ 0 := by rintro rfl;contradiction
    have hs (p : ℕ) (hp : p∈pile k n A a) := (pile_spec hlarge hu hA hp).2.resolve_left
      (fun h => hne h.1)
    have hcnt := (mem_filter.mp ha).2
    obtain ⟨p,hp⟩ := card_pos.mp ((Nat.zero_le _).trans_lt hcnt)
    refine ⟨(hs p hp).1,(hs p hp).2.1,hcnt,bundle hlarge
      (fun i hi => (pile_spec hlarge hu hA hi).1) (by omega),?_⟩
    intro i hi
    exact ⟨(pile_spec hlarge hu hA hi).1,(mem_filter.mp hi).2,(hs _ hi).2.2⟩
  intro a _ b _ hne
  exact disjoint_left.mpr fun _ ha hb => hne ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)

#print axioms zeros
#print axioms alternatives
end
end GN53.Packets.Three.Labels
