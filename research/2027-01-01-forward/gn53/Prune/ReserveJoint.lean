import CleanCluster
import Row11
import PairMass
import Longer
/- GN53 joint extension. Uses the four read-only knapsack-slots handoff
   modules (Prune, ReplaceOne, Refresh, CleanCluster) and Row11.keeps. -/
namespace GN53.Slots.Joint
open Finset Packets Packets.Chen Filter
open scoped Classical
set_option maxHeartbeats 1800000

def rows (k : ℕ) := 2^(k/100)
def count (k : ℕ) := longer k (height k^2/48000)

lemma reserve {k n : ℕ} (hk : 2200 ≤ k) (hu : n < 2*2^k) :
    4*k < 2^(k/9) ∧ 6*k^3*rows k*n < 3^(slots k)*2^(k/9) := by
  have hm : k+1 ≤ rows k := by
    unfold rows
    have := growth (a:=k/100) (by omega)
    omega
  have hpow : 2^20*(rows k)^8 ≤ 2^(k/9) := by
    unfold rows
    rw [←pow_mul,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hr := Nat.le_self_pow (by decide : (8:ℕ)≠0) (rows k)
  refine ⟨by omega,?_⟩
  have h1 : 36*k^3*rows k*factor k ≤ 2^(k/9) := by
    unfold factor
    refine le_trans ?_ hpow
    calc
      _ ≤ 36*(rows k)^3*rows k*(16384*(rows k)^4) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3)))
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm 4))
      _ ≤ _ := by norm_num; linarith only [Nat.zero_le (rows k ^ 8)]
  have hn := hu.trans (Nat.mul_lt_mul_of_pos_left (slots_bounds hk).2.2.2 (by decide))
  rw [pow_succ] at hn
  have hp : 0<6*k^3*rows k := by unfold rows; positivity
  linarith only [Nat.mul_lt_mul_of_pos_left hn hp,Nat.mul_le_mul_left (3^(slots k)) h1]

lemma budget {k n : ℕ} (hk : 2200 ≤ k) (hh : 48000 ≤ height k)
    (hc : 0 < (keep k n).card)
    (hb : height k^2*(admiss n (modulus k)).card*len k ≤
      768000*k*(k+1)^2*(keep k n).card) :
    2 ≤ count k ∧ count k ≤ k ∧
    16*((admiss n (modulus k)).card*(3^(count k)-1)) < (keep k n).card := by
  have hq : 1 ≤ height k^2 / 48000 := Nat.div_pos
    (hh.trans (Nat.le_self_pow (by decide) _)) (by decide)
  obtain ⟨hl,hu,_⟩ := longer_bounds hk hq (Nat.div_le_self _ _)
  refine ⟨hl,hu,longer_count hk hq (Nat.div_le_self _ _) hc ?_⟩
  have h := Nat.mul_le_mul_right ((admiss n (modulus k)).card*len k)
    (Nat.div_mul_le_self (height k^2) 48000)
  linarith only [h,hb]

theorem pool {k n : ℕ} {B : Finset ℕ} (hk : 2200 ≤ k)
    (hp : ∀ x ∈ keep k n, GoodPair n (modulus k) x)
    (hc : 16*((admiss n (modulus k)).card*(3^(count k)-1)) < (keep k n).card)
    (hb : B ⊆ keep k n) (hhalf : (keep k n).card ≤ 2*B.card) :
    ∃ j ∈ Icc 1 2, ∃ v ∈ admiss n (modulus k), ∃ Q ⊆ B,
      4*(3^(count k)-1) < Q.card ∧
      ∀ x ∈ Q, (fac n x).length = j ∧ x % modulus k = v := by
  let f := fun x => ((fac n x).length, x % modulus k)
  let T := Icc (1:ℕ) 2 ×ˢ admiss n (modulus k)
  have hm := (sparse_units hk).1
  have hf : ∀ x ∈ B, f x ∈ T := by
    intro x hx
    obtain ⟨hs,h2⟩ := mem_filter.mp (hb hx)
    have h1 := (mem_filter.mp hs).2.2.1
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨List.length_pos_iff.mpr
      ((Nat.primeFactorsList_ne_nil _).mpr h1),h2⟩,admiss_mem (by omega) (hp x (hb hx))⟩
  obtain ⟨⟨j,v⟩,hj,hh⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (n:=4*(3^(count k)-1)) hf (by
      unfold T
      rw [card_product,show (Icc (1:ℕ) 2).card = 2 by decide]
      linarith only [hc,hhalf])
  refine ⟨j,(mem_product.mp hj).1,v,(mem_product.mp hj).2,_,filter_subset _ _,hh,?_⟩
  exact fun x hx => Prod.mk.inj (mem_filter.mp hx).2

#print axioms reserve
#print axioms budget
#print axioms pool
end GN53.Slots.Joint
