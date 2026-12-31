import Ninth
namespace GN53.Packets
open Finset Filter
open Barycenter.BV (P5)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

def qset (k : ℕ) := (upper (2^k)).filter fun q => q+5*len k < 2*2^k

lemma qset_card {k : ℕ} (hk : 30000 ≤ k) :
    2^k ≤ 8*(k+1)*(qset k).card := by
  let S := upper (2^k)
  let H := Icc (2*2^k-5*len k) (2*2^k)
  have hsub : S ⊆ qset k ∪ H := by
    intro q hq
    by_cases h : q+5*len k < 2*2^k
    · exact mem_union_left _ (mem_filter.mpr ⟨hq,h⟩)
    have := mem_range.mp (mem_filter.mp hq).1
    exact mem_union_right _ (mem_Icc.mpr ⟨by omega,by omega⟩)
  have hcard : H.card ≤ 5*len k+1 := by unfold H; rw [Nat.card_Icc]; omega
  have h₁ := (card_le_card hsub).trans (card_union_le _ _)
  have h₂ : 2^k ≤ S.card * (2*(k+1)) := upper_card (a:=k/18) (by omega) (by omega) (by omega)
  have h₃ := (arithmetic (show 2200 ≤ k by omega)).2.2
  have h₄ := growth (a:=k) (by omega)
  have h₅ := Nat.mul_le_mul_left (2*(k+1)) (h₁.trans (Nat.add_le_add_left hcard _))
  linarith only [h₂,h₃,h₄,h₅,hk]

lemma deep {k : ℕ} (hk : 30000 ≤ k) :
    128*(k+1)^7*limit k ≤ len k := by
  have h₁ : k+1 ≤ sieveLevel k := by
    have := growth (a:=k/146) (by omega)
    unfold sieveLevel
    omega
  have h₂ : width k ≤ 2^(17*(k/18)) := by
    have h := (window_range (show 2200 ≤ k by omega)).2.1
    exact le_trans (Nat.div_le_self _ _) (by omega)
  have h₃ := (arithmetic (show 2200 ≤ k by omega)).1
  calc
    _ = (k+1)^5*(128*(k+1)^2*limit k) := by ring
    _ ≤ (sieveLevel k)^5 * 2^(17*(k/18)) := Nat.mul_le_mul (Nat.pow_le_pow_left h₁ _) (h₃.trans h₂)
    _ ≤ (sieveLevel k)^145 := by
      unfold sieveLevel
      rw [← pow_mul,← pow_add,← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ len k := (large_scale hk).1

def wide (k : ℕ) := len k/(k+1)+1
def offset (k p : ℕ) := (p-4*len k)/wide k

lemma choose_stock {k n : ℕ} {A : Finset ℕ} (hk : 30000 ≤ k)
    (ha : ∀ p∈A, 4*len k < p ∧ p ≤ 5*len k ∧ P5 n (sieveLevel k) p)
    (hc : len k ≤ 17*(k+1)^2*A.card) :
    ∃ t ∈ Icc 1 5, ∃ L : ℕ, 2*(k/3)*wide k+k ≤ L ∧ k+2*(k/3)*(L+wide k) ≤ 2^k ∧
      ∃ P : Finset ℕ, 32*(k+1)*limit k < P.card ∧
        ∀ p∈P, L ≤ p ∧ p < L+wide k ∧ 5 ≤ p ∧ p < 2^k/2 ∧ p ≤ 5*len k ∧
          P5 n (sieveLevel k) p ∧ order n p = t := by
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
  have hmap : ∀ p∈A, f p ∈ (Icc 1 5) ×ˢ (range (k+1)) := by
    intro p hp
    obtain ⟨hl,hu,_,h,_,hh⟩ := ha _ hp
    refine mem_product.mpr ⟨mem_Icc.mpr ⟨?_,hh⟩,mem_range.mpr ((Nat.div_lt_iff_lt_mul hw).mpr ?_)⟩
    · exact List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil _).mpr h)
    · omega
  have hbig : ((Icc (1:ℕ) 5) ×ˢ (range (k+1))).card * (32*(k+1)*limit k) < A.card := by
    rw [card_product,card_range,show (Icc (1:ℕ) 5).card = 5 by decide]
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (17*(k+1)^2))
    refine lt_of_lt_of_le ?_ ((deep hk).trans hc)
    have hpos : 0 < limit k := by unfold limit; positivity
    have hdiff : 2720 < 128*(k+1)^3 := by
      have := Nat.le_self_pow (by decide : (3:ℕ) ≠ 0) (k+1)
      omega
    have h := Nat.mul_lt_mul_of_pos_right hdiff (show 0 < (k+1)^4*limit k by positivity)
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
#print axioms choose_stock

def overlap (k : ℕ) (P : Finset ℕ) (m : ℕ) :=
  P.filter (fun p => m-p ∈ qset k)
def shifts (k : ℕ) (P : Finset ℕ) :=
  (range (2*2^k)).filter (fun m => limit k < (overlap k P m).card)

lemma popular {k : ℕ} {P : Finset ℕ} (hk : 30000 ≤ k)
    (hp : 32*(k+1)*limit k < P.card) (hs : ∀ p∈P, p ≤ 5*len k) :
    2^k < 16*(k+1)*(shifts k P).card := by
  let f : ℕ × ℕ → ℕ := fun a => a.1+a.2
  let R := P ×ˢ qset k
  let J := range (2*2^k)
  have hm : Set.MapsTo f (R : Set (ℕ × ℕ)) (J : Set ℕ) := by
    rintro ⟨p,q⟩ ha
    obtain ⟨hp,hq⟩ := mem_product.mp ha
    have h := (mem_filter.mp hq).2
    have := hs _ hp
    exact mem_range.mpr (show p+q < 2*2^k by omega)
  have hcard : P.card*(qset k).card ≤ 2*2^k*limit k+(shifts k P).card*P.card := by
    rw [← card_product,card_eq_sum_card_fiberwise hm]
    have hf : ∀ m∈J, (R.filter fun a => f a=m).card ≤
        limit k + if m ∈ shifts k P then P.card else 0 := by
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
    rw [sum_add_distrib,← sum_filter,show J.filter (fun m => m ∈ shifts k P) = shifts k P by
      ext m
      exact mem_filter.trans (and_iff_right_of_imp fun hi => (mem_filter.mp hi).1)]
    simp [J]
  have h₁ := Nat.mul_le_mul_left P.card (qset_card hk)
  have h₂ := Nat.mul_le_mul_left (8*(k+1)) hcard
  have h₃ := Nat.mul_lt_mul_of_pos_left hp (show 0 < 2^k by positivity)
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le P.card)
  linarith only [h₁,h₂,h₃]
#print axioms popular
end
end GN53.Packets
