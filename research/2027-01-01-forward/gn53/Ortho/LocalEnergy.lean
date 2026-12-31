import SplitEnergy
namespace GN53.Slots.High
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000

def Good (Q : Finset ℕ) (u J h : ℕ) : Prop :=
  u ≤ Q.card ∧ ∀ s ∈ Icc 2 h, J^s*disjointEnergy Q s ≤ Q.card^s

lemma disjoint_mono {A B : Finset ℕ} (hs : A ⊆ B) (s : ℕ) :
    disjointEnergy A s ≤ disjointEnergy B s := by
  have ht : A.powersetCard s ⊆ B.powersetCard s := by
    intro w hw
    exact mem_powersetCard.mpr ⟨(mem_powersetCard.mp hw).1.trans hs,(mem_powersetCard.mp hw).2⟩
  exact card_le_card (filter_subset_filter _ (product_subset_product ht ht))

lemma disjoint_zero (Q : Finset ℕ) : disjointEnergy Q 0 = 1 := by
  simp [disjointEnergy,disjointPairs,filter_singleton]

lemma disjoint_one (Q : Finset ℕ) : disjointEnergy Q 1 = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  rintro ⟨U,V⟩ hw
  obtain ⟨huv,hd,he⟩ := mem_filter.mp hw
  obtain ⟨i,hi⟩ := card_eq_one.mp (mem_powersetCard.mp (mem_product.mp huv).1).2
  obtain ⟨j,hj⟩ := card_eq_one.mp (mem_powersetCard.mp (mem_product.mp huv).2).2
  change U = {i} at hi
  change V = {j} at hj
  subst U V
  simp [total] at he
  subst j
  simp at hd

theorem dense_energy {A B : Finset ℕ} {u J h : ℕ} (hh : 1 ≤ h) (hj : 0 < J)
    (hg : Good B u J h) (hs : A ⊆ B) (hd : B.card ≤ J*A.card) :
    energy A h ≤ h*A.card^h := by
  have he (s : ℕ) (hsh : s ≤ h) : disjointEnergy A s ≤ A.card^s := by
    by_cases h0 : s=0
    · simp [h0,disjoint_zero]
    by_cases h1 : s=1
    · simp [h1,disjoint_one]
    apply le_of_mul_le_mul_left _ (show 0 < J^s by positivity)
    have hb := hg.2 s (mem_Icc.mpr ⟨by omega,hsh⟩)
    exact (Nat.mul_le_mul_left _ (disjoint_mono hs _)).trans
      (hb.trans ((Nat.pow_le_pow_left hd s).trans_eq (mul_pow J A.card s)))
  refine (energy_split A h).trans ?_
  rw [← add_sum_erase _ _ (show 1 ∈ range (h+1) from mem_range.mpr (by omega)),
    disjoint_one,mul_zero,zero_add]
  refine (sum_le_sum (g:=fun _ => A.card^h) ?_).trans ?_
  · intro s hs'
    have hsh : s ≤ h := Nat.le_of_lt_succ (mem_range.mp (mem_erase.mp hs').2)
    refine (Nat.mul_le_mul_left _ (he s hsh)).trans_eq ?_
    rw [← pow_add,Nat.sub_add_cancel hsh]
  · rw [sum_const,smul_eq_mul,card_erase_of_mem (mem_range.mpr (by omega)),card_range]
    simp

def coefficient (h : ℕ) := 10^h * h.factorial

theorem choose_floor {y h : ℕ} (hy : 10*h ≤ y) :
    y^h ≤ coefficient h * (y/5).choose h := by
  have he : y ≤ 10*(y/5+1-h) := by omega
  have hl := (y/5).pow_sub_le_descFactorial h
  rw [Nat.descFactorial_eq_factorial_mul_choose] at hl
  refine (Nat.pow_le_pow_left he h).trans ?_
  rw [mul_pow,coefficient,mul_assoc]
  exact Nat.mul_le_mul_left _ hl

theorem dense_threshold {y h r L : ℕ} (hh : 1 ≤ h) (hl : 10*h ≤ L)
    (hy : L ≤ y) (hr : (4*h+1)^r * h * (coefficient h)^2 < L^h) :
    (4*h+1)^r*(h*y^h) < ((y/5).choose h)^2 := by
  have hy' : 0 < y := by omega
  have hp := Nat.mul_lt_mul_of_pos_right (hr.trans_le (Nat.pow_le_pow_left hy h))
    (show 0 < y^h by positivity)
  have ht := Nat.pow_le_pow_left (choose_floor (hl.trans hy)) 2
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le ((coefficient h)^2))
  linarith only [hp,ht]

#print axioms dense_energy
#print axioms dense_threshold
end
end GN53.Slots.High

