import Geometry11
namespace GN53.Packets.Three.Labels
open Finset Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

def pile (k n : ℕ) (A : Finset ℕ) (a : ℕ) := A.filter fun p => tag k n p = a
def richKeys (k n : ℕ) (A : Finset ℕ) :=
  (range (cap k+1)).filter fun a => 2*((k+1)*limit k) < (pile k n A a).card

lemma pile_spec {k n : ℕ} {A : Finset ℕ} (hk : 30000 ≤ k) (hu : n < 2*2^k)
    (ha : ∀ p∈A, Valid k n p) {p a : ℕ} (hp : p ∈ pile k n A a) :
    Valid k n p ∧ Safe k n p a := by
  obtain ⟨hm,rfl⟩ := mem_filter.mp hp
  exact ⟨ha _ hm,labelled hk hu (ha _ hm)⟩

lemma bound_piles {k n : ℕ} {A : Finset ℕ} (hk : 30000 ≤ k) (hu : n < 2*2^k)
    (ha : ∀ p∈A, Valid k n p) (hzero : 0 ∉ richKeys k n A) :
    A.card ≤ (cap k+1)*(2*((k+1)*limit k))+(richKeys k n A).card*(len k/sieveLevel k+1) := by
  have hm : Set.MapsTo (tag k n) (A : Set ℕ) (range (cap k+1) : Set ℕ) := by
    intro p hp
    apply mem_range.mpr
    rcases labelled hk hu (ha p hp) with ⟨ht,_⟩|⟨_,ht,_⟩ <;> omega
  have hh (a : ℕ) (ha' : a∈range (cap k+1)) :
      (pile k n A a).card ≤ 2*((k+1)*limit k) +
        if a ∈ richKeys k n A then len k/sieveLevel k+1 else 0 := by
    split
    · rename_i hm'
      have hne : a ≠ 0 := by rintro rfl; contradiction
      obtain ⟨p,hp⟩ := card_pos.mp ((Nat.zero_le _).trans_lt (mem_filter.mp hm').2)
      have h₀ := (pile_spec hk hu ha hp).2.resolve_left (fun h => hne h.1)
      refine le_add_left (occupied (n:=n) h₀.1 ?_)
      intro q hq
      obtain ⟨hv,h⟩ := pile_spec hk hu ha hq
      exact ⟨hv,(h.resolve_left (fun h' => hne h'.1)).2.2.1⟩
    rename_i hm'
    rw [add_zero]
    exact le_of_not_gt fun h => hm' (mem_filter.mpr ⟨ha',h⟩)
  rw [card_eq_sum_card_fiberwise hm]
  refine (sum_le_sum hh).trans ?_
  rw [sum_add_distrib,←sum_filter,show (range (cap k+1)).filter (fun i => i ∈ richKeys k n A) =
      richKeys k n A by
    ext i
    exact mem_filter.trans (and_iff_right_of_imp (fun h => (mem_filter.mp h).1))]
  simp

lemma many_keys {k n : ℕ} {A : Finset ℕ} (hk : 30000 ≤ k) (hu : n < 2*2^k)
    (ha : ∀ p∈A, Valid k n p)
    (hc : len k ≤ 30*(k+1)^2*A.card) (hzero : 0 ∉ richKeys k n A) :
    sieveLevel k ≤ 120*(k+1)^2*(richKeys k n A).card := by
  have h₀ := Nat.mul_le_mul_left (30*(k+1)^2) (bound_piles hk hu ha hzero)
  have h₁ := room hk
  have h₂ := Nat.mul_le_mul_right ((k+1)^3*limit k) (show 15 ≤ cap k by
    unfold cap
    exact (by decide : 15 ≤ 2^4).trans (Nat.pow_le_pow_right (by decide) (by omega)))
  have h₃ : len k ≤ 60*(k+1)^2*(richKeys k n A).card*(len k/sieveLevel k+1) := by
    linarith only [h₀,h₁,h₂,hc]
  have hz : sieveLevel k ≤ len k :=
    (Nat.le_self_pow (by decide : (22:ℕ)≠0) _).trans
      (Barycenter.BV.Dynamic.Rich.near (by unfold sieveLevel; exact Nat.one_le_pow _ _ (by decide))
        (large_scale hk).1)
  have hp : 0 < len k := lt_of_lt_of_le (by unfold sieveLevel; positivity) hz
  have hs : (len k/sieveLevel k+1)*sieveLevel k ≤ 2*len k := by
    rw [add_mul,one_mul]
    have := Nat.div_mul_le_self (len k) (sieveLevel k)
    omega
  apply le_of_mul_le_mul_right _ hp
  linarith only [Nat.mul_le_mul_right (sieveLevel k) h₃,
    Nat.mul_le_mul_left (60*(k+1)^2*(richKeys k n A).card) hs]

#print axioms bound_piles
#print axioms many_keys
end
end GN53.Packets.Three.Labels
