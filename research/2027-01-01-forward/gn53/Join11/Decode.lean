import Uniform
import Base9
open Finset Real Filter GN53.Packets Barycenter.BV Barycenter.Sifting
open scoped Classical ArithmeticFunction.vonMangoldt
noncomputable section
namespace GN53.ChenMean
set_option maxHeartbeats 2000000

def cols (U m : ℕ) := m.divisors.filter (fun j => U < j ∧ U < m/j)
def grain (a : ℕ → ℝ) (U m : ℕ) := ∑ j ∈ cols U m, a (m/j) * Λ j

lemma grain_bounds {a : ℕ → ℝ} (ha : ∀ i, a i ∈ Set.Icc (0:ℝ) 1) (U m : ℕ) :
    0 ≤ grain a U m ∧ grain a U m ≤ log m := by
  constructor
  · exact sum_nonneg fun j _ => mul_nonneg (ha _).1 ArithmeticFunction.vonMangoldt_nonneg
  refine (sum_le_sum (s:=cols U m) (g:=fun j => Λ j) (fun j _ =>
      mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (ha _).2)).trans ?_
  rw [← ArithmeticFunction.vonMangoldt_sum]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
    ArithmeticFunction.vonMangoldt_nonneg

lemma fold_ap (a : ℕ → ℝ) (X U q r : ℕ) (hu : 1 ≤ U) :
    (ap (fun i => a i) X U q r).re =
    ∑ m ∈ Icc 1 X, if m ≡ r [MOD q] then grain a U m else 0 := by
  unfold ap
  simp only [Complex.re_sum,apply_ite Complex.re,Complex.zero_re,col,← Complex.ofReal_mul,
    Complex.ofReal_re,grain,ite_sum_zero]
  rw [sum_sigma',sum_sigma']
  refine sum_bij (fun x _ => ⟨x.1*x.2,x.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩ h
    simp only [mem_sigma,mem_Ioc,mem_filter] at h
    have h₁ := (Nat.le_div_iff_mul_le (show 0 < i by omega)).mp h.2.2
    rw [mul_comm] at h₁
    have hj : 0 < j := by omega
    have h₂ : 0 < i*j := Nat.mul_pos (by omega) hj
    simp only [mem_sigma,mem_Icc,cols,mem_filter,Nat.mem_divisors,Nat.mul_div_cancel _ hj]
    exact ⟨⟨h₂,h₁⟩,⟨dvd_mul_left _ _,h₂.ne'⟩,h.2.1.1,h.1.1⟩
  · rintro ⟨i,j⟩ h ⟨b,c⟩ _ he
    simp only [mem_sigma,mem_Ioc,mem_filter] at h
    simp only [Sigma.mk.injEq,heq_eq_eq] at he
    obtain ⟨eq,rfl⟩ := he
    rw [Nat.eq_of_mul_eq_mul_right (show 0 < j by omega) eq]
  · rintro ⟨m,j⟩ h
    simp only [mem_sigma,mem_Icc,cols,mem_filter,Nat.mem_divisors] at h
    have hj : 0 < j := by omega
    have hi : 0 < m/j := by omega
    have hm := Nat.div_mul_cancel h.2.1.1
    refine ⟨⟨m/j,j⟩,?_,?_⟩
    · simp only [mem_sigma,mem_Ioc,mem_filter]
      exact ⟨⟨h.2.2.2,(Nat.le_div_iff_mul_le hu).mpr
        ((Nat.mul_le_mul_left _ h.2.2.1.le).trans (hm.le.trans h.1.2))⟩,
        ⟨h.2.2.1,(Nat.le_of_dvd h.1.1 h.2.1.1).trans h.1.2⟩,
        (Nat.le_div_iff_mul_le hi).mpr (by rw [mul_comm,hm]; exact h.1.2)⟩
    · simp only [hm]
  · rintro ⟨i,j⟩ h
    simp only [mem_sigma,mem_Ioc,mem_filter] at h
    simp only [Nat.mul_div_cancel _ (show 0 < j by omega)]

lemma mass_eq (a : ℕ → ℂ) (X U : ℕ) (hu : 1 ≤ U) :
    actualMass a X U = ap a X U 1 0 := by
  apply sum_congr rfl
  intro i hi
  have hi' := mem_Ioc.mp hi
  have hh : U ≤ X/i := (Nat.le_div_iff_mul_le (by omega : 0 < i)).mpr (by
    rw [mul_comm]; exact (Nat.le_div_iff_mul_le hu).mp hi'.2)
  unfold line Chebyshev.psi
  rw [Nat.floor_natCast,Nat.floor_natCast,←Complex.ofReal_sub,
    ←sum_sdiff_eq_sub (Ioc_subset_Ioc le_rfl hh)]
  have eq : (Ioc U X).filter (· ≤ X/i) = Ioc 0 (X/i) \ Ioc 0 U := by
    have := Nat.div_le_self X i
    ext j
    simp [Finset.mem_sdiff]
    omega
  rw [eq,Complex.ofReal_sum,mul_sum]
  simp [col,Nat.ModEq,Nat.mod_one]

#print axioms grain_bounds
#print axioms fold_ap
#print axioms mass_eq
end GN53.ChenMean

