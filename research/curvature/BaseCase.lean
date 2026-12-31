import Mathlib
namespace CurvatureCase
set_option maxRecDepth 8192
def chain (i : ℕ) : ℕ :=
  [5,17,59,359,797,1709,3299,4919,7013,9533,12227,15107,18269,22013,
   25943,31139,36473,42209,48119,54347][i]?.getD 0

theorem first_instance :
    ∃ f : ℕ → ℕ,
      (∀ i < 20, 5 ≤ f i ∧ f i < 524288 ∧ Nat.Prime (f i) ∧ Nat.Prime (1048576-f i)) ∧
      (∀ i < 19, f i < f (i+1)) ∧
      ∀ i < 18, ∃ r ∈ Finset.Icc 2 (20^2), Nat.Prime r ∧
        f i + f (i+2) = 2*f (i+1) + 6*r := by
  refine ⟨chain, ?_, ?_, ?_⟩
  · intro i hi
    interval_cases i <;> norm_num [chain]
  · intro i hi
    interval_cases i <;> norm_num [chain]
  · intro i hi
    refine ⟨(chain i + chain (i+2) - 2*chain (i+1))/6, ?_⟩
    interval_cases i <;> norm_num [chain]

end CurvatureCase
#print axioms CurvatureCase.first_instance
