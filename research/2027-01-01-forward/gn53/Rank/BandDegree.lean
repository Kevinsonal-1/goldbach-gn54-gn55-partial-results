import SparseDegree
/- Counting neighbours through common prime factors, in the actual band.
   The packing-by-quotients argument adapts local Separate11.collisions
   and Separate11.blocked. No ANT or number-theoretic supply is imported. -/
namespace GN53.General.Sparse.Band
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

def clean (n z x : ℕ) := x < n ∧ (n-x).primeFactorsList.length ≤ 2 ∧
  ∀ p : ℕ, Nat.Prime p → p ∣ n-x → z ≤ p
def clash (n x y : ℕ) := ¬ Nat.Coprime (n-x) (n-y)

variable {n z D x p : ℕ} {Q : Finset ℕ}

lemma stretch (hz : 0 < z) (hband : ∀ y ∈ Q, 4*D < y ∧ y ≤ 5*D ∧ y < n)
    (hp : z ≤ p) (hx : x ∈ Q) (hd : p ∣ n-x) :
    ((Q.filter fun y => p ∣ n-y).erase x).card ≤ D/z := by
  let U := Q.filter fun y => p ∣ n-y
  let f := fun y => (y - 4*D)/z
  have hsep (a b : ℕ) (ha : a ∈ U) (hb : b ∈ U) (he : f a=f b) : a ≤ b := by
    obtain ⟨ha,ha'⟩ := mem_filter.mp ha
    obtain ⟨hb,hb'⟩ := mem_filter.mp hb
    have hu := hband _ ha
    have hv := hband _ hb
    by_contra! h
    have hh : p ∣ a-b := by
      rw [show a-b=n-b-(n-a) by omega]
      exact Nat.dvd_sub hb' ha'
    have h1 := hp.trans (Nat.le_of_dvd (by omega) hh)
    have h2 := Nat.div_mul_le_self (b-4*D) z
    have h3 := Nat.lt_mul_div_succ (a-4*D) hz
    rw [mul_add,mul_one,mul_comm z] at h3
    unfold f at he
    rw [he] at h3
    omega
  have hcard : U.card ≤ D/z + 1 := by
    rw [← card_range (D/z+1)]
    apply card_le_card_of_injOn f
    · intro y hy
      have hh := hband _ (mem_filter.mp hy).1
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : y-4*D ≤ D)))
    intro a ha b hb he
    exact le_antisymm (hsep a b ha hb he) (hsep b a hb ha he.symm)
  have hxx : x ∈ U := mem_filter.mpr ⟨hx,hd⟩
  have hh := card_erase_add_one hxx
  change (U.erase x).card ≤ _
  omega

lemma neighbours (hz : 0 < z) (hband : ∀ y ∈ Q, 4*D < y ∧ y ≤ 5*D)
    (hc : ∀ y ∈ Q, clean n z y) (hx : x ∈ Q) :
    (∑ y ∈ Q, edge (clash n) x y) ≤ ((2*(D/z):ℕ):ℝ) := by
  let S := (n-x).primeFactorsList.toFinset
  let B := fun p => (Q.filter fun y => p ∣ n-y).erase x
  have hsub : (Q.filter (fun y => x ≠ y ∧ (clash n x y ∨ clash n y x))) ⊆ S.biUnion B := by
    intro y hy
    obtain ⟨hy,he,hbad⟩ := mem_filter.mp hy
    have hh : ¬ Nat.Coprime (n-x) (n-y) := by
      rcases hbad with h|h
      · exact h
      · exact fun h' => h h'.symm
    obtain ⟨p,hp,hd,hv⟩ := Nat.Prime.not_coprime_iff_dvd.mp hh
    exact mem_biUnion.mpr ⟨p,List.mem_toFinset.mpr
      ((Nat.mem_primeFactorsList (Nat.sub_ne_zero_of_lt (hc _ hx).1)).mpr ⟨hp,hd⟩),
      mem_erase.mpr ⟨he.symm,mem_filter.mpr ⟨hy,hv⟩⟩⟩
  have hb : ∀ p ∈ S, (B p).card ≤ D/z := by
    intro p hp
    have hp' := Nat.prime_of_mem_primeFactorsList (List.mem_toFinset.mp hp)
    have hd := Nat.dvd_of_mem_primeFactorsList (List.mem_toFinset.mp hp)
    exact stretch hz (fun y hy => ⟨(hband _ hy).1,(hband _ hy).2,(hc _ hy).1⟩)
      ((hc _ hx).2.2 p hp' hd) hx hd
  have hs : S.card ≤ 2 := (List.toFinset_card_le _).trans (hc _ hx).2.1
  unfold edge
  rw [sum_boole]
  apply Nat.cast_le.mpr
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  exact (sum_le_sum hb).trans (by simpa using Nat.mul_le_mul_right (D/z) hs)

#print axioms neighbours
end
end GN53.General.Sparse.Band
