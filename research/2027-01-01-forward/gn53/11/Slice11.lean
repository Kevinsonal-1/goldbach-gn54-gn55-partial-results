import Switch
/- Uses GN53.Packets.Chen from the local knapsack-chen project.
   The initial sorted-list decomposition follows Chen.switch_case.
   Both thresholds and the two residual classes are specific to this module. -/
namespace GN53.Packets.Slice
open Finset Chen
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

def light (n r : ℕ) : Prop := r^24 < n^7
def hitsCount (n p : ℕ) := ((fac n p).filter fun r => decide (light n r)).length
def charge (k n : ℕ) := ∑ p∈sift k n, hitsCount n p

def Mid (n r b : ℕ) : Prop :=
  r.Prime ∧ b.Prime ∧ n ≤ r^8 ∧ r ≤ b ∧ n^7 ≤ b^24 ∧ r*b*b < n

def Case (n p : ℕ) (L : Prop) : Prop := ∃ r b c : ℕ,
  Mid n r b ∧ c.Prime ∧ b ≤ c ∧ n-p = r*b*c ∧ (L ↔ light n r)
def pool (k n : ℕ) (L : Prop) := (sift k n).filter fun p => Case n p L

lemma fourth {n r b : ℕ} (hr : n ≤ r^8) (hb : n^7 ≤ b^24) :
    n ≤ r*b^3 := by
  apply le_of_pow_le_pow_left₀ (by decide : (8:ℕ) ≠ 0) (Nat.zero_le _)
  rw [mul_pow,←pow_mul]
  exact (show n^8 = n*n^7 by ring).le.trans (Nat.mul_le_mul hr hb)

lemma classify {k n p : ℕ} (hp : p ∈ sift k n)
    (hL : 2 < (fac n p).length) (hE : hitsCount n p < 2) :
    (hitsCount n p = 1 ∧ Case n p True) ∨ (hitsCount n p = 0 ∧ Case n p False) := by
  obtain ⟨hi,_,hq,_,hr⟩ := mem_filter.mp hp
  have hpos := (mem_Ioc.mp hi).1
  have hprod : (fac n p).prod = n-p := Nat.prod_primeFactorsList (by omega)
  have hsort := (Nat.primeFactorsList_sorted (n-p)).pairwise
  change (fac n p).Pairwise (· ≤ ·) at hsort
  have hpr : ∀ r ∈ fac n p, Nat.Prime r := fun _ h => Nat.prime_of_mem_primeFactorsList h
  unfold hitsCount at *
  generalize fac n p = xs at *
  rcases xs with _|⟨r, _|⟨b, _|⟨c, t⟩⟩⟩ <;> simp at hL
  simp only [List.pairwise_cons,List.mem_cons,forall_eq_or_imp] at hsort
  have hrb : r ≤ b := hsort.1.1
  have hbc : b ≤ c := hsort.2.1.1
  simp only [List.prod_cons] at hprod
  have ht : 0 < t.prod := by
    by_contra! h
    rw [show t.prod=0 by omega] at hprod
    simp at hprod
    omega
  have hlt : r*(b*c) < n := by
    have hh := Nat.mul_le_mul_left r (Nat.mul_le_mul_left b
      (Nat.le_mul_of_pos_right c ht))
    omega
  have hb : n^7 ≤ b^24 := by
    by_contra! hh
    have h₁ : light n r := lt_of_le_of_lt (Nat.pow_le_pow_left hrb _) hh
    have h₂ : light n b := hh
    simp [List.filter_cons,h₁,h₂] at hE
  have hr' := hr r (by simp)
  have ht' : t = [] := by
    by_contra hn
    obtain ⟨x,l,rfl⟩ := List.exists_cons_of_ne_nil hn
    have hcx : c ≤ x := hsort.2.2.1 x (by simp)
    rw [List.prod_cons] at hprod ht
    have hl : 0 < l.prod := Nat.pos_of_mul_pos_left ht
    have hm : b^3 ≤ b*(c*(x*l.prod)) := by
      rw [show b^3=b*(b*b) by ring]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hbc
        ((hbc.trans hcx).trans (Nat.le_mul_of_pos_right _ hl)))
    have hh := (fourth hr' hb).trans (Nat.mul_le_mul_left r hm)
    omega
  subst t
  have hb' : ¬ light n b := not_lt.mpr hb
  have hc' : ¬ light n c := not_lt.mpr (hb.trans (Nat.pow_le_pow_left hbc _))
  have hm : Mid n r b := ⟨hpr _ (by simp),hpr _ (by simp),hr',hrb,hb,by
    rw [mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hbc)) hlt⟩
  have he : n-p = r*b*c := by simpa [mul_assoc] using hprod.symm
  by_cases h : light n r
  · exact Or.inl ⟨by simp [h,hb',hc'],r,b,c,hm,hpr _ (by simp),hbc,he,by simp [h]⟩
  exact Or.inr ⟨by simp [h,hb',hc'],r,b,c,hm,hpr _ (by simp),hbc,he,by simp [h]⟩

theorem two_weights (k n : ℕ) :
    2*(sift k n).card ≤ charge k n + (pool k n True).card +
      2*(pool k n False).card + 2*(keep k n).card := by
  have h (p : ℕ) (hp : p ∈ sift k n) :
      2 ≤ hitsCount n p + (if Case n p True then 1 else 0) +
        (if Case n p False then 2 else 0) +
        (if (fac n p).length ≤ 2 then 2 else 0) := by
    by_cases hL : (fac n p).length ≤ 2
    · split_ifs <;> omega
    by_cases hE : hitsCount n p < 2
    · rcases classify hp (by omega) hE with ⟨he,ht⟩|⟨he,ht⟩
      · simp only [ht,ite_true,he]
        omega
      simp only [ht,ite_true,he]
      omega
    split_ifs <;> omega
  have hh := sum_le_sum h
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,← sum_filter] at hh
  simpa [charge,pool,keep,mul_comm] using hh

#print axioms classify
#print axioms two_weights
end
end GN53.Packets.Slice
