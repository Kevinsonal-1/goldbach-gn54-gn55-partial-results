import Mathlib
namespace CurvatureShift
open Finset
open scoped Classical
noncomputable section
variable (A I Y : Finset ℕ) (y : ℕ → ℕ → ℕ) (bad : Finset ℕ)

def failures (a : ℕ) := I.filter fun i => y a i ∈ bad

theorem total
    (inj : ∀ i ∈ I, Set.InjOn (fun a => y a i) (A : Set ℕ)) :
    ∑ a ∈ A, (failures I y bad a).card ≤ I.card * bad.card := by
  have eq (a : ℕ) : (failures I y bad a).card =
      ∑ i ∈ I, if y a i ∈ bad then 1 else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rfl
  simp_rw [eq]
  rw [sum_comm,← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i hi
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  apply card_le_card_of_injOn (fun a => y a i)
  · intro a ha
    exact (mem_filter.mp ha).2
  · intro a ha b hb h
    exact inj i hi (mem_filter.mp ha).1 (mem_filter.mp hb).1 h

theorem many (D : ℕ)
    (inj : ∀ i ∈ I, Set.InjOn (fun a => y a i) (A : Set ℕ)) :
    (A.filter fun a => D ≤ (failures I y bad a).card).card * D ≤ I.card * bad.card := by
  let S := A.filter fun a => D ≤ (failures I y bad a).card
  calc
    _ = ∑ _a ∈ S, D := by simp [S]
    _ ≤ ∑ a ∈ S, (failures I y bad a).card := sum_le_sum fun a ha => (mem_filter.mp ha).2
    _ ≤ ∑ a ∈ A, (failures I y bad a).card := sum_le_sum_of_subset (filter_subset _ _)
    _ ≤ _ := total A I y bad inj

theorem physical (offset : ℕ → ℕ) (e D : ℕ) :
    (A.filter fun a => D ≤ (failures I (fun b i => e+6*(b+offset i)) bad a).card).card * D
      ≤ I.card * bad.card := by
  apply many
  intro i _ a _ b _ h
  dsimp at h
  omega

theorem weighted (w E B : ℕ → ℝ) (C H : ℝ)
    (he : ∀ d ∈ Y, 0 ≤ E d) (hb : ∀ d ∈ Y, E d ≤ B d)
    (hs : ∑ d ∈ Y, E d ≤ H) (hc : ∑ d ∈ Y, (w d)^2 * B d ≤ C) :
    (∑ d ∈ Y, w d * E d)^2 ≤ C * H := by
  have h1 (d : ℕ) (hd : d ∈ Y) :
      w d * E d = w d * Real.sqrt (E d) * Real.sqrt (E d) := by
    rw [mul_assoc,← sq,Real.sq_sqrt (he d hd)]
  have h2 : ∑ d ∈ Y, (w d * Real.sqrt (E d))^2 ≤ C := by
    refine (sum_le_sum ?_).trans hc
    intro d hd
    rw [mul_pow,Real.sq_sqrt (he d hd)]
    exact mul_le_mul_of_nonneg_left (hb d hd) (sq_nonneg _)
  have h3 : ∑ d ∈ Y, (Real.sqrt (E d))^2 ≤ H :=
    (sum_congr rfl fun d hd => Real.sq_sqrt (he d hd)).le.trans hs
  rw [sum_congr rfl h1]
  exact (sum_mul_sq_le_sq_mul_sq Y (fun d => w d * Real.sqrt (E d))
    (fun d => Real.sqrt (E d))).trans (mul_le_mul h2 h3
      (sum_nonneg fun _ _ => sq_nonneg _) ((sum_nonneg fun _ _ => sq_nonneg _).trans h2))

#print axioms total
#print axioms many
#print axioms physical
#print axioms weighted
end
end CurvatureShift
