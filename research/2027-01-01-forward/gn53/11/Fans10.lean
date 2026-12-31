import Triple10
import Joint9
namespace GN53.Packets.Three
open Finset Filter
open Barycenter.BV.Dynamic.Rich (P3)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

def rounds (k : ℕ) := (2*k/5)/(Nat.log 2 (32*(k+1))+1)
def reserve (k r : ℕ) := (32*(k+1))^r * limit k
def joins (k : ℕ) (P : Finset ℕ) (w : ℕ) :=
  (range (2*2^k)).filter (fun m => w < (overlap k P m).card)

lemma rounds_cap (k : ℕ) : (32*(k+1))^(rounds k) ≤ 2^(2*k/5) := by
  let b := Nat.log 2 (32*(k+1))+1
  have h : 32*(k+1) ≤ 2^b := (Nat.lt_pow_succ_log_self (by decide : 1<2) _).le
  refine (Nat.pow_le_pow_left h _).trans ?_
  rw [←pow_mul]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_div_le _ _)

lemma deep_three {k : ℕ} (hk : 30000 ≤ k) :
    128*(k+1)^3*reserve k (rounds k) ≤ len k := by
  have h₁ : k+1 ≤ 2^(k/100) := by
    have := growth (a:=k/100) (by omega)
    omega
  have h₂ : 3^(k/3-2) ≤ 2^(8*(k/15+1)) := by
    rw [pow_mul]
    refine le_trans ?_ (Nat.pow_le_pow_left (by decide : 3^5 ≤ 2^8) (k/15+1))
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h₃ : (sieveLevel k)^22 ≤ len k :=
    Barycenter.BV.Dynamic.Rich.near (by unfold sieveLevel; exact Nat.one_le_pow _ _ (by decide))
      (large_scale hk).1
  unfold reserve limit
  refine le_trans (Nat.mul_le_mul
    (Nat.mul_le_mul (show 128 ≤ 2^7 by decide) (Nat.pow_le_pow_left h₁ 3))
    (Nat.mul_le_mul (rounds_cap k) (Nat.mul_le_mul ((Nat.le_succ k).trans h₁) h₂))) ?_
  refine le_trans ?_ h₃
  unfold sieveLevel
  simp only [←pow_mul,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma many_stock {k n : ℕ} {A : Finset ℕ} (hk : 30000 ≤ k)
    (ha : ∀ p∈A, 4*len k < p ∧ p ≤ 5*len k ∧ P3 n (sieveLevel k) p)
    (hc : len k ≤ 30*(k+1)^2*A.card) :
    ∃ t ∈ Icc 1 3, ∃ L : ℕ, 2*(k/3)*wide k+k ≤ L ∧ k+2*(k/3)*(L+wide k) ≤ 2^k ∧
      ∃ P : Finset ℕ, reserve k (rounds k) < P.card ∧
        ∀ p∈P, L ≤ p ∧ p < L+wide k ∧ 5 ≤ p ∧ p < 2^k/2 ∧ p ≤ 5*len k ∧
          P3 n (sieveLevel k) p ∧ order n p = t := by
  have h₀ : k+1 ≤ len k := by
    have h := (width_info (show 2200 ≤ k by omega)).1
    have := (arithmetic (show 2200 ≤ k by omega)).2.1
    have : width k ≤ lower k := Nat.div_le_self _ _
    omega
  have h₁ : len k < (k+1)*wide k := Nat.lt_mul_div_succ _ (by omega)
  have h₂ : (k+1)*wide k ≤ 2*len k := by
    have := Nat.mul_div_le (len k) (k+1)
    unfold wide
    rw [mul_add,mul_one]
    omega
  have hw : 0 < wide k := Nat.succ_pos _
  let f := fun p => (order n p,offset k p)
  have hmap : ∀ p∈A, f p ∈ (Icc 1 3) ×ˢ (range (k+1)) := by
    intro p hp
    obtain ⟨hl,hu,_,h,_,hh⟩ := ha _ hp
    refine mem_product.mpr ⟨mem_Icc.mpr ⟨?_,hh⟩,mem_range.mpr ((Nat.div_lt_iff_lt_mul hw).mpr ?_)⟩
    · exact List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil _).mpr h)
    · omega
  have hbig : ((Icc (1:ℕ) 3) ×ˢ (range (k+1))).card * (reserve k (rounds k)) < A.card := by
    rw [card_product,card_range,show (Icc (1:ℕ) 3).card = 3 by decide]
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (30*(k+1)^2))
    refine lt_of_lt_of_le ?_ ((deep_three hk).trans hc)
    have hpos : 0 < reserve k (rounds k) := by unfold reserve limit; positivity
    have h := Nat.mul_pos (show 0 < (k+1)^3 by positivity) hpos
    linarith only [h]
  obtain ⟨⟨t,i⟩,hti,hcard⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmap hbig
  obtain ⟨ht,hi⟩ := mem_product.mp hti
  have hi' : i < k+1 := mem_range.mp hi
  let L := 4*len k+i*wide k
  have hsmall : L+wide k ≤ 6*len k := by
    have := Nat.mul_le_mul_right (wide k) (show i+1 ≤ k+1 by omega)
    rw [add_mul,one_mul] at this
    unfold L; omega
  have htop := (arithmetic (show 2200 ≤ k by omega)).2.2
  have h₃ := Nat.mul_le_mul_right (wide k) (show 2*(k/3) ≤ k+1 by omega)
  have h₄ := Nat.mul_le_mul (show 2*(k/3) ≤ k+1 by omega) hsmall
  have h₅ := Nat.le_mul_of_pos_left (len k) (show 0 < k+1 by omega)
  refine ⟨t,ht,L,by unfold L; omega,by linarith only [h₄,h₅,htop,h₀],_,hcard,?_⟩
  intro p hp
  obtain ⟨hp,he⟩ := mem_filter.mp hp
  obtain ⟨hl,hu,hpr⟩ := ha _ hp
  have he' : order n p = t ∧ (p-4*len k)/wide k = i := Prod.mk.inj he
  have h₆ := Nat.div_mul_le_self (p-4*len k) (wide k)
  have h₇ := Nat.lt_mul_div_succ (p-4*len k) hw
  rw [he'.2] at h₆ h₇
  rw [mul_add,mul_one,mul_comm (wide k)] at h₇
  have h₈ : 16*len k ≤ 2^k := (Nat.mul_le_mul_right _ (show 16 ≤ 16*(k+1) by omega)).trans htop
  unfold L
  exact ⟨by omega,by omega,by omega,by omega,hu,hpr,he'.1⟩
#print axioms many_stock

lemma popular_for {k w : ℕ} {P : Finset ℕ} (hk : 30000 ≤ k)
    (hp : 32*(k+1)*w < P.card) (hs : ∀ p∈P, p ≤ 5*len k) :
    2^k < 16*(k+1)*(joins k P w).card := by
  let f : ℕ × ℕ → ℕ := fun a => a.1+a.2
  let R := P ×ˢ qset k
  let J := range (2*2^k)
  have hm : Set.MapsTo f (R : Set (ℕ × ℕ)) (J : Set ℕ) := by
    rintro ⟨p,q⟩ ha
    obtain ⟨hp,hq⟩ := mem_product.mp ha
    have h := (mem_filter.mp hq).2
    have := hs _ hp
    exact mem_range.mpr (show p+q < 2*2^k by omega)
  have hcard : P.card*(qset k).card ≤ 2*2^k*w+(joins k P w).card*P.card := by
    rw [← card_product,card_eq_sum_card_fiberwise hm]
    have hf : ∀ m∈J, (R.filter fun a => f a=m).card ≤
        w + if m ∈ joins k P w then P.card else 0 := by
      intro m hm'
      have h₁ : (R.filter fun a => f a=m).card ≤ (overlap k P m).card := by
        apply card_le_card_of_injOn Prod.fst
        · rintro ⟨p,q⟩ ha
          obtain ⟨ha,he⟩ := mem_filter.mp ha
          obtain ⟨hp,hq⟩ := mem_product.mp ha
          change p+q=m at he
          exact mem_filter.mpr ⟨hp,by simpa [← he] using hq⟩
        rintro ⟨p,q⟩ ha ⟨p',q'⟩ hb he
        have h₁ : p+q=m := (mem_filter.mp ha).2
        have h₂ : p'+q'=m := (mem_filter.mp hb).2
        change p=p' at he
        exact Prod.ext he (show q=q' by omega)
      refine h₁.trans ?_
      split
      · exact le_add_left (card_filter_le _ _)
      · rename_i hbad
        rw [add_zero]
        exact le_of_not_gt fun h => hbad (mem_filter.mpr ⟨hm',h⟩)
    refine (sum_le_sum hf).trans ?_
    rw [sum_add_distrib,← sum_filter,show J.filter (fun m => m ∈ joins k P w) = joins k P w by
      ext m
      exact mem_filter.trans (and_iff_right_of_imp fun hi => (mem_filter.mp hi).1)]
    simp [J]
  have h₁ := Nat.mul_le_mul_left P.card (qset_card hk)
  have h₂ := Nat.mul_le_mul_left (8*(k+1)) hcard
  have h₃ := Nat.mul_lt_mul_of_pos_left hp (show 0 < 2^k by positivity)
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le P.card)
  linarith only [h₁,h₂,h₃]
#print axioms popular_for
end
end GN53.Packets.Three
