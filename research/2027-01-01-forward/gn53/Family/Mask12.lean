import Impact12
namespace GN53.Arc
open Finset Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

def remaining (k n : ℕ) (x : ℕ) := x.Prime ∧ x∉pairs k n

lemma blocked {k n x : ℕ} (h : remaining k n x) (hl : 5≤x) (hu : x<2^k/2) :
    ¬(n-x).Prime :=
  fun hp => h.2 (mem_filter.mpr ⟨mem_range.mpr hu,hl,h.1,hp⟩)

def theta (P : ℕ → Prop) [DecidablePred P] (A : Finset ℕ) := ∑ p∈A.filter P, log p

lemma deviation {k n : ℕ} (A : Finset ℕ) :
    |theta Nat.Prime A-theta (remaining k n) A| ≤
      ((k+1:ℕ):ℝ)*(A ∩ pairs k n).card := by
  let S := A ∩ pairs k n
  have sub : S ⊆ A.filter Nat.Prime := by
    intro x hx
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hx
    exact mem_filter.mpr ⟨h₁,(mem_filter.mp h₂).2.2.1⟩
  have he : A.filter Nat.Prime \ S=A.filter (remaining k n) := by
    ext x
    simp only [S,remaining,mem_filter,mem_sdiff,mem_inter]
    tauto
  have hh := sum_sdiff sub (f:=fun x : ℕ => log (x:ℝ))
  rw [he] at hh
  have ee : theta Nat.Prime A-theta (remaining k n) A=∑ x∈S,log x := by
    unfold theta
    exact sub_eq_iff_eq_add'.mpr hh.symm
  have hg (x : ℕ) (hx : x∈S) : 0≤log x ∧ log x≤((k+1:ℕ):ℝ) := by
    obtain ⟨hr,hl,_⟩ := mem_filter.mp (mem_inter.mp hx).2
    have := mem_range.mp hr
    have hp : (1:ℝ)≤x := by exact_mod_cast (show 1≤x by omega)
    have hu : (x:ℝ)≤2^k := by exact_mod_cast (show x≤2^k by omega)
    refine ⟨log_nonneg hp,(log_le_log (by linarith) hu).trans ?_⟩
    rw [log_pow]
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2))
      (Nat.cast_nonneg (α:=ℝ) k)]
  rw [ee,abs_of_nonneg (sum_nonneg (fun x hx => (hg x hx).1))]
  exact (sum_le_sum (fun x hx => (hg x hx).2)).trans_eq
    (by rw [sum_const,nsmul_eq_mul,mul_comm])

theorem masked_AP {k n : ℕ} {D : Finset ℕ} {U : ℕ → Finset ℕ}
    (hk : 10000000≤k) (hn : 2^k≤n) (ht : ¬target k n)
    (hd : ∀ d∈D,0<d ∧ d≤2^(k/2) ∧ Squarefree d)
    (hr : ∀ d∈D,∀ x∈U d,∀ y∈U d,x%d=y%d) :
    ∑ d∈D, (W d:ℝ)*|theta Nat.Prime (U d)-theta (remaining k n) (U d)| ≤
      (2:ℝ)^(63*k/64) := by
  have hh := impact (U:=fun d => U d ∩ pairs k n) hk hn ht hd
    (fun _ _ => inter_subset_right)
    (fun d h x hx y hy => hr d h x (mem_inter.mp hx).1 y (mem_inter.mp hy).1)
  rw [mul_sum] at hh
  refine le_trans ?_ (show ∑ d∈D,((k+1:ℕ):ℝ)*((W d:ℝ)*(U d ∩ pairs k n).card) ≤
    (2:ℝ)^(63*k/64) by exact_mod_cast hh)
  apply sum_le_sum
  intro d _
  rw [mul_left_comm ((k+1:ℕ):ℝ)]
  exact mul_le_mul_of_nonneg_left (deviation _) (by positivity)

#print axioms blocked
#print axioms deviation
#print axioms masked_AP
end
end GN53.Arc
