import Star
import Conjectures.Goldbach.ChenProgressionsNThirtieth.Core

set_option autoImplicit false
noncomputable section
namespace Chord.Chen
open Finset ChenCore

def pool (N v a : ℕ) :=
  (roughCand N v a).filter fun m => Squarefree m ∧ m.primeFactors.card ≤ 2

def score (N v a : ℕ) : ℝ :=
  (∑ m ∈ roughCand N v a, weightW (occVec N m))
    - (∑ m ∈ roughSqfreeGe3Cand N v a, max (weightW (occVec N m)) 0)
    - 576 * ((roughNonSqfreeCand N v a).card : ℝ)

theorem score_le {N : ℕ} (hN : 4 ≤ N) (v a : ℕ) :
    score N v a ≤ 2*((pool N v a).card : ℝ) := by
  have h2 : 2*((pool N v a).card : ℝ) = ∑ _m ∈ pool N v a, (2:ℝ) := by
    rw [sum_const,nsmul_eq_mul,mul_comm]
  have h3 : 576 * ((roughNonSqfreeCand N v a).card : ℝ) =
      ∑ _m ∈ roughNonSqfreeCand N v a, (576:ℝ) := by
    rw [sum_const,nsmul_eq_mul,mul_comm]
  rw [score,h2,h3,pool,roughSqfreeGe3Cand,roughNonSqfreeCand,
    sum_filter,sum_filter,sum_filter,← sum_sub_distrib,← sum_sub_distrib]
  apply sum_le_sum
  intro m hm
  by_cases hsq : Squarefree m
  · by_cases hk : m.primeFactors.card ≤ 2
    · have h := weightW_le_two_of_le_two_factors (v := occVec N m)
        (by rwa [occVec_length])
      simp only [hsq,hk,show ¬3 ≤ m.primeFactors.card by omega,not_true_eq_false,
        and_false,true_and,ite_false,ite_true,sub_zero]
      exact h
    · simp [hsq,hk,show 3 ≤ m.primeFactors.card by omega]
  · have hl : (occVec N m).length ≤ 15 := by
      rw [occVec_length]
      exact primeFactors_card_le_15_of_roughCand hN hm
    have hb := (le_abs_self _).trans (abs_weightW_le_576 hl)
    simpa [hsq,sub_nonpos] using hb

theorem pool_floor {N v a : ℕ} (hN : 4 ≤ N)
    {D S e₁ e₂ : ℝ} (hm : 0 ≤ mainScale N v) (hgap : 41/1000 ≤ D-S)
    (h1 : (D-1/200)*mainScale N v - e₁ ≤
      ∑ m ∈ roughCand N v a, weightW (occVec N m))
    (h2 : (∑ m ∈ roughSqfreeGe3Cand N v a, max (weightW (occVec N m)) 0) ≤
      (S+1/200)*mainScale N v + e₂)
    (h3 : 576*((roughNonSqfreeCand N v a).card:ℝ) ≤ 1/200 * mainScale N v)
    (he : e₁+e₂ ≤ 6/1000 * mainScale N v) :
    mainScale N v / 100 ≤ ((pool N v a).card:ℝ) := by
  have hs := score_le hN v a
  unfold score at hs
  linarith only [h1,h2,h3,he,hs,mul_le_mul_of_nonneg_right hgap hm]

theorem error_peel {N v : ℕ} {E : ℕ → ℝ} {B : ℝ} {A : Finset ℕ}
    (hv : v ∈ A) (he : ∀ i ∈ A, 0 ≤ E i)
    (hs : ∑ i ∈ A, E i ≤ B)
    (hb : B ≤ 6/1000 * mainScale N v) : E v ≤ 6/1000 * mainScale N v :=
  (single_le_sum he hv).trans (hs.trans hb)
#print axioms pool_floor



def residue (d : ℕ) (z : ℕ × ℕ) := 2*(z.1+d*(z.2-d))+1

lemma residue_address {d p : ℕ} {z : ℕ × ℕ} (hz : z ∈ grid d)
    (hp : p % (2*(d*d)) = residue d z) : address d p = z := by
  have hx := mem_range.mp (mem_product.mp hz).1
  have hy := (mem_Ico.mp (mem_product.mp hz).2).1
  have hd : 0 < d := by omega
  rw [Nat.mod_mul,residue] at hp
  have he : p/2 % (d*d) = z.1+d*(z.2-d) := by omega
  apply Prod.ext
  · change p/2 % d = z.1
    rw [← Nat.mod_mod_of_dvd (p/2) (dvd_mul_right d d),he,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hx]
  · change d + p/2/d % d = z.2
    rw [← Nat.mod_mul_right_div_self,he,Nat.add_mul_div_left _ _ hd,Nat.div_eq_of_lt hx]
    omega

def paritySum (N v a : ℕ) :=
  ∑ m ∈ pool N v a, (-1:ℝ)^m.primeFactors.card

theorem prime_from_pool {N d : ℕ} {z : ℕ × ℕ} (hz : z ∈ grid d) (he : Even N) :
    let v := 2*(d*d)
    let a := residue d z
    ((pool N v a).card:ℝ) - paritySum N v a ≤ 2 * wt d N z := by
  intro v a
  let P := (pool N v a).filter (fun m => m.primeFactors.card = 1)
  have hbound : P.card ≤ hits d N {z} := by
    unfold hits
    apply card_le_card_of_injOn (fun m => N-m)
    · intro m hm
      obtain ⟨hm',h1⟩ := mem_filter.mp hm
      obtain ⟨hr,hs,_⟩ := mem_filter.mp hm'
      obtain ⟨p,hp,heq⟩ := mem_image.mp (mem_filter.mp hr).1
      obtain ⟨hi,hpr,hres,hnd⟩ := mem_filter.mp hp
      obtain ⟨hp2,hpN⟩ := mem_Icc.mp hi
      have hpm : N-m = p := by omega
      have hp3 : 3 ≤ p := by
        by_contra! h
        have h2 : p=2 := by omega
        exact hnd (h2.symm ▸ even_iff_two_dvd.mp he)
      have hmp : m.Prime := by
        obtain ⟨q,hq⟩ := card_eq_one.mp h1
        have h := Nat.prod_primeFactors_of_squarefree hs
        rw [hq,prod_singleton] at h
        have hq' := Nat.prime_of_mem_primeFactors (show q ∈ m.primeFactors by simp [hq])
        exact h ▸ hq'
      have hm3 : 3 ≤ m := by
        have hodd := Nat.odd_iff.mp (hpr.odd_of_ne_two (by omega))
        have he' := even_iff_two_dvd.mp he
        omega
      have haddr := residue_address (p := p) hz hres
      change N-m ∈ _
      rw [hpm]
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨hp3,by omega⟩,hpr⟩,
        by rw [heq]; exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hm3,by omega⟩,hmp⟩⟩,
        mem_singleton.mpr haddr⟩
    · intro m hm k hk h
      have hb (x : ℕ) (hx : x ∈ P) : x ≤ N := by
        obtain ⟨p,_,rfl⟩ := mem_image.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hx).1).1).1
        exact Nat.sub_le _ _
      have h1 := hb m hm
      have h2 := hb k hk
      change N-m=N-k at h
      omega
  have hwt := sum_hits (d := d) (n := N) {z}
  rw [sum_singleton] at hwt
  rw [hwt]
  apply le_trans _ (mul_le_mul_of_nonneg_left (by exact_mod_cast hbound : (P.card:ℝ) ≤ hits d N {z})
    (by norm_num : (0:ℝ) ≤ 2))
  have hleft : ((pool N v a).card:ℝ) = ∑ _ ∈ pool N v a, (1:ℝ) := by simp
  have hright : 2*(P.card:ℝ) = ∑ _ ∈ P, (2:ℝ) := by simp [mul_comm]
  rw [hleft,hright,paritySum,← sum_sub_distrib]
  unfold P
  rw [sum_filter]
  apply sum_le_sum
  intro m hm
  have h2 := (mem_filter.mp hm).2.2
  interval_cases m.primeFactors.card <;> norm_num
#print axioms prime_from_pool
end Chord.Chen

