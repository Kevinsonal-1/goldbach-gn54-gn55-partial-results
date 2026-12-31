import Star
set_option autoImplicit false
noncomputable section
namespace Chord.Isolation
open Finset

def coin (S : Finset ℕ) (i : ℕ) : ℝ := if i ∈ S then 1 else -1
def flip (i : ℕ) (S : Finset ℕ) := if i ∈ S then S.erase i else insert i S

lemma flip_twice (i : ℕ) (S : Finset ℕ) : flip i (flip i S) = S := by
  by_cases h : i ∈ S <;> simp [flip,h]

lemma flip_mem {i N : ℕ} (hi : i < N) {S : Finset ℕ} (hs : S ∈ (range N).powerset) :
    flip i S ∈ (range N).powerset := by
  rw [mem_powerset] at *
  unfold flip
  split
  · exact (erase_subset _ _).trans hs
  · exact insert_subset (mem_range.mpr hi) hs

lemma flip_zero {i N : ℕ} (hi : i < N) (F : Finset ℕ → ℝ)
    (hf : ∀ S, F (flip i S) = -F S) : ∑ S ∈ (range N).powerset, F S = 0 := by
  have he : (∑ S ∈ (range N).powerset, F S) =
      ∑ S ∈ (range N).powerset, F (flip i S) :=
    sum_bij' (fun S _ => flip i S) (fun S _ => flip i S)
      (fun _ hs => flip_mem hi hs) (fun _ hs => flip_mem hi hs)
      (fun S _ => flip_twice i S) (fun S _ => flip_twice i S)
      (fun S _ => by rw [flip_twice])
  simp only [hf,sum_neg_distrib] at he
  linarith

lemma coin_flip (i : ℕ) (S : Finset ℕ) : coin (flip i S) i = -coin S i := by
  by_cases h : i ∈ S <;> simp [coin,flip,h]

lemma coin_other {i j : ℕ} (h : j ≠ i) (S : Finset ℕ) : coin (flip i S) j = coin S j := by
  by_cases hh : i ∈ S <;> simp [coin,flip,h,hh]

def active (N d a p : ℕ) : Prop :=
  p < N ∧ p ≠ N-p ∧ (L d p = a ∨ L d (N-p) = a)
instance (N d a p : ℕ) : Decidable (active N d a p) := by unfold active; infer_instance

def jitter (N d a p : ℕ) (S : Finset ℕ) : ℝ :=
  if active N d a p then (if p < N-p then 1 else -1)*coin S (min p (N-p)) else 0

def weight (N d a p : ℕ) (S : Finset ℕ) : ℝ := 1+jitter N d a p S

lemma jitter_zero (N d a p : ℕ) :
    ∑ S ∈ (range N).powerset, jitter N d a p S = 0 := by
  by_cases hp : active N d a p
  · apply flip_zero (lt_of_le_of_lt (min_le_left p (N-p)) hp.1)
    intro S
    simp only [jitter,ite_eq_left hp,coin_flip,mul_neg]
  · simp [jitter,hp]

lemma pair_zero {N p q : ℕ} (d a : ℕ) (hpq : p ≠ q) (hs : p+q ≠ N) :
    ∑ S ∈ (range N).powerset, jitter N d a p S * jitter N d a q S = 0 := by
  by_cases hp : active N d a p
  · by_cases hq : active N d a q
    · have he : min q (N-q) ≠ min p (N-p) := by have := hp.1; have := hq.1; omega
      apply flip_zero (lt_of_le_of_lt (min_le_left p (N-p)) hp.1)
      intro S
      simp only [jitter,ite_eq_left hp,ite_eq_left hq,coin_flip,coin_other he,mul_neg,neg_mul]
    · simp [jitter,hq]
  · simp [jitter,hp]

theorem pair_unbiased {N p q : ℕ} (d a : ℕ) (hpq : p ≠ q) (hs : p+q ≠ N) :
    (∑ S ∈ (range N).powerset, weight N d a p S * weight N d a q S) =
      ((range N).powerset.card:ℝ) := by
  simp only [weight,add_mul,mul_add,one_mul,mul_one,sum_add_distrib,jitter_zero,
    pair_zero d a hpq hs,sum_const,nsmul_eq_mul,add_zero]

theorem target_zero {N d a p q : ℕ} (S : Finset ℕ)
    (hp : 0 < p) (hq : 0 < q) (hs : p+q = N) (hne : p ≠ q) (ha : L d p = a) :
    weight N d a p S * weight N d a q S = 0 := by
  have h1 : N-p=q := by omega
  have h2 : N-q=p := by omega
  have h3 : active N d a p := ⟨by omega,by omega,Or.inl ha⟩
  have h4 : active N d a q := ⟨by omega,by omega,Or.inr (by rwa [h2])⟩
  simp only [weight,jitter,ite_eq_left h3,ite_eq_left h4,h1,h2,min_comm q p]
  unfold coin
  split_ifs <;> first | omega | norm_num
#print axioms pair_unbiased
#print axioms target_zero


theorem target_label_zero {N d a p : ℕ} (S : Finset ℕ)
    (hp : p ∈ labels N) (hc : 2*p ≠ N) (ha : L d p = a) :
    weight N d a p S * weight N d a (N-p) S = 0 := by
  have h1 := (label_bounds hp).1
  have h2 := (label_bounds (label_complement hp).1).1
  exact target_zero S (by omega) (by omega) (by omega) (by omega) ha

theorem other_sum {N n : ℕ} (hn : n ≠ N) (d a : ℕ) (F : ℕ → ℝ) :
    let P := (labels n).filter (fun p => 2*p ≠ n)
    (∑ S ∈ (range N).powerset, ∑ p ∈ P,
      F p * (weight N d a p S * weight N d a (n-p) S)) =
    ((range N).powerset.card:ℝ) * ∑ p ∈ P, F p := by
  intro P
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro p hp
  obtain ⟨hp',he⟩ := mem_filter.mp hp
  have h1 := (label_bounds hp').2.1
  have h2 := (label_bounds hp').1
  rw [← mul_sum,pair_unbiased d a (by omega : p ≠ n-p) (by omega : p+(n-p) ≠ N),mul_comm]
#print axioms target_label_zero
#print axioms other_sum
end Chord.Isolation

