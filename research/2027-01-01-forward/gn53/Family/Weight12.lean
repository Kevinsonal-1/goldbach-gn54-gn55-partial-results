import Core9
namespace GN53.Arc
open Finset
open scoped Classical
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 65536

def W (m : ℕ) := 4^m.primeFactors.card
def V (k : ℕ) := 2^(k/6+46876)

lemma big_product {m : ℕ} (hm : 0 < m) :
    (5^6)^(m.primeFactors.card-15625) ≤ m := by
  let S := m.primeFactors \ range 15625
  have he : S.card+15625 ≥ m.primeFactors.card := by
    have hs : m.primeFactors ⊆ S ∪ range 15625 := by
      intro p hp
      by_cases h : p∈range 15625
      · exact mem_union_right _ h
      exact mem_union_left _ (mem_sdiff.mpr ⟨hp,h⟩)
    simpa using (card_le_card hs).trans (card_union_le _ _)
  have hd : (∏ i∈S,i) ∣ m := (prod_dvd_prod_of_subset S m.primeFactors
    (fun i => i) sdiff_subset).trans (Nat.prod_primeFactors_dvd m)
  refine le_trans (Nat.pow_le_pow_right (by decide : 0<5^6)
    (by omega : m.primeFactors.card-15625 ≤ S.card)) ?_
  rw [←prod_const]
  refine le_trans (prod_le_prod₀ (fun _ _ => Nat.zero_le _) ?_) (Nat.le_of_dvd hm hd)
  intro i hi
  have h := (mem_sdiff.mp hi).2
  rw [mem_range] at h
  omega

lemma modest {k m : ℕ} (hm : 0 < m) (hu : m≤2^k) :
    5^m.primeFactors.card ≤ V k := by
  let t := m.primeFactors.card-15625
  have h₁ : 5^t ≤ 2^(k/6+1) := by
    apply le_of_pow_le_pow_left₀ (by decide : (6:ℕ)≠0) (by positivity)
    rw [←pow_mul,mul_comm t,pow_mul,←pow_mul (2:ℕ)]
    exact (big_product hm).trans (hu.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  have h₂ (u : ℕ) : 5^u ≤ (2:ℕ)^(3*u) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide : 5≤(2:ℕ)^3) u
  unfold V
  refine le_trans (Nat.pow_le_pow_right (by decide : 0<5)
    (by unfold t;omega : m.primeFactors.card ≤ t+15625)) ?_
  rw [pow_add,show k/6+46876=k/6+1+3*15625 by omega,pow_add (2:ℕ) (k/6+1)]
  exact Nat.mul_le_mul h₁ (h₂ 15625)

lemma weighted {k m : ℕ} {D : Finset ℕ} (hm : 0 < m) (hu : m≤2^k)
    (hs : ∀ d∈D, Squarefree d) (hd : ∀ d∈D,d ∣ m) :
    ∑ d∈D,W d ≤ V k := by
  have hi : Set.InjOn Nat.primeFactors (D:Set ℕ) := by
    intro d h e h' he
    have ha := Nat.prod_primeFactors_of_squarefree (hs d h)
    rw [he,Nat.prod_primeFactors_of_squarefree (hs e h')] at ha
    exact ha.symm
  have hb : D.image Nat.primeFactors ⊆ m.primeFactors.powerset := by
    intro T ht
    obtain ⟨d,h,rfl⟩ := mem_image.mp ht
    exact mem_powerset.mpr (Nat.primeFactors_mono (hd d h) hm.ne')
  have he : 5^m.primeFactors.card = ∑ T∈m.primeFactors.powerset,4^T.card := by
    have hh := prod_one_add (s:=m.primeFactors) (f:=fun _ => (4:ℕ))
    simpa using hh
  refine le_trans ?_ (modest hm hu)
  rw [he]
  refine le_trans ?_ (sum_le_sum_of_subset hb)
  rw [sum_image hi]
  exact le_rfl

#print axioms big_product
#print axioms modest
#print axioms weighted
end GN53.Arc
