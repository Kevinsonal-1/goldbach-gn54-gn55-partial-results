import Round5
namespace GN55
open Matrix Finset
noncomputable section
variable {d : ℕ}
abbrev Test6 (d : ℕ) := Matrix (Ix d) (Ix d) ℤ

def mean6 (d : ℕ) (S : Finset ℕ) := ∑ n ∈ S, actual d n
def scatter (d : ℕ) (S : Finset ℕ) := ∑ n ∈ S, actual d n * (actual d n)ᵀ
def cross6 (S : Finset ℕ) (T V : Test6 d) :=
  ∑ n ∈ S, ((T * actual d n) * (V * actual d n)ᵀ).trace
def optimum (S : Finset ℕ) (T : Test6 d) (a : ℤ) :=
  0 < a ∧ T * scatter d S = a • (mean6 d S)ᵀ

theorem cross6_entry (S : Finset ℕ) (T V : Test6 d) :
    cross6 S T V = ∑ n ∈ S, ∑ i, ∑ j,
       (T*actual d n) i j * (V*actual d n) i j := by
  simp only [cross6,Matrix.trace,Matrix.diag,Matrix.mul_apply,transpose_apply]

theorem cross6_self (S : Finset ℕ) (T : Test6 d) :
    cross6 S T T = secondMoment S T := by
  simp only [cross6_entry,secondMoment,squares,sq]

theorem cross6_bound (S : Finset ℕ) (T V : Test6 d) :
    (cross6 S T V)^2 ≤ secondMoment S T * secondMoment S V := by
  let f := fun (A : Test6 d) (z : ℕ × Ix d × Ix d) => (A * actual d z.1) z.2.1 z.2.2
  have hh := sum_mul_sq_le_sq_mul_sq (S ×ˢ (univ ×ˢ univ)) (f T) (f V)
  simpa only [cross6_entry,secondMoment,squares,sum_product,f] using hh

theorem cross6_eval (S : Finset ℕ) (T V : Test6 d) :
    cross6 S T V = (T * scatter d S * Vᵀ).trace := by
  simp only [cross6,scatter,Matrix.mul_sum,Matrix.sum_mul,Matrix.trace_sum,transpose_mul,
    Matrix.mul_assoc]

theorem fit6_eval {S : Finset ℕ} {T : Test6 d} {a : ℤ} (ho : optimum S T a)
    (V : Test6 d) : cross6 S T V = a * firstMoment S V := by
  rw [cross6_eval,ho.2,Matrix.smul_mul,← transpose_mul,trace_smul,trace_transpose,smul_eq_mul]
  simp only [mean6,Matrix.mul_sum,Matrix.trace_sum,firstMoment]

theorem fit6_bound {S : Finset ℕ} {T : Test6 d} {a : ℤ} (ho : optimum S T a)
    (V : Test6 d) :
    a * (firstMoment S V)^2 ≤ firstMoment S T * secondMoment S V := by
  have hh := cross6_bound S T V
  rw [← cross6_self S T,fit6_eval ho T,fit6_eval ho V] at hh
  apply (mul_le_mul_iff_right₀ ho.1).mp
  linear_combination hh

theorem batch_exact {S : Finset ℕ} {T : Test6 d} {a : ℤ} (ho : optimum S T a)
    (K : ℤ) (hK : 0 ≤ K) :
    (∃ V : Test6 d, K * secondMoment S V < (firstMoment S V)^2) ↔
      K * a < firstMoment S T := by
  constructor
  · rintro ⟨V,hV⟩
    by_contra! h
    have hv : 0 ≤ secondMoment S V := sum_nonneg fun _ _ => squares_nn _
    have hh := fit6_bound ho V
    have hu := mul_le_mul_of_nonneg_right h hv
    have hl := mul_lt_mul_of_pos_left hV ho.1
    linarith only [hl,hu,hh]
  · intro h
    have ht : 0 < firstMoment S T := lt_of_le_of_lt (mul_nonneg hK ho.1.le) h
    refine ⟨T,?_⟩
    rw [← cross6_self S T,fit6_eval ho T,← mul_assoc,sq]
    exact mul_lt_mul_of_pos_right h ht
end
end GN55
#print axioms GN55.fit6_bound
#print axioms GN55.batch_exact
