import Scale12
namespace GN53.Arc
open Finset Real
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_le_log)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

def remainder (x : ℕ) : ℝ := if x.Prime then 0 else vonMangoldt x
def window (k : ℕ) := Ico 5 (2^k/2)
def convolution (k n : ℕ) := ∑ x∈window k,vonMangoldt x * vonMangoldt (n-x)

lemma higher {n : ℕ} (hn : 1≤n) {S : Finset ℕ} (hs : S ⊆ Ioc 0 n) :
    ∑ x∈S,remainder x ≤ 2*√(n:ℝ)*log n := by
  have hu := Chebyshev.psi_sub_theta_le (show (1:ℝ)≤n by exact_mod_cast hn)
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast] at hu
  have eq (x : ℕ) : remainder x = if ¬x.Prime then vonMangoldt x else 0 := by
    unfold remainder;split <;> simp_all
  simp_rw [eq]
  rw [←sum_filter]
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hs)
    (fun _ _ _ => vonMangoldt_nonneg)).trans hu

lemma point {n x k : ℕ} (hn : 2^k≤n) (hx : x∈window k) :
    vonMangoldt x * vonMangoldt (n-x) ≤
      (if x∈pairs k n then (log n)^2 else 0) + log n * (remainder x + remainder (n-x)) := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp hx
  have hn' : 0<n := by omega
  have h₀ : 0≤log n := log_natCast_nonneg _
  have h₁ : vonMangoldt x ≤ log n := vonMangoldt_le_log.trans
    (log_le_log (by exact_mod_cast (by omega : 0<x)) (by exact_mod_cast (by omega : x≤n)))
  have h₂ : vonMangoldt (n-x) ≤ log n := vonMangoldt_le_log.trans
    (log_le_log (by exact_mod_cast (by omega : 0<n-x)) (by exact_mod_cast Nat.sub_le n x))
  have hr (v : ℕ) : 0≤remainder v := by unfold remainder;split;exact le_rfl;exact vonMangoldt_nonneg
  have hi : 0≤(if x∈pairs k n then (log n)^2 else 0) := by split <;> positivity
  by_cases h : x.Prime
  · by_cases hq : (n-x).Prime
    · have hm : x∈pairs k n := mem_filter.mpr ⟨mem_range.mpr hu,hl,h,hq⟩
      rw [ite_eq_left hm,sq]
      exact le_add_of_le_of_nonneg (mul_le_mul h₁ h₂ vonMangoldt_nonneg h₀)
        (mul_nonneg h₀ (add_nonneg (hr _) (hr _)))
    have h₃ : vonMangoldt (n-x) ≤ remainder x + remainder (n-x) := by
      simp [remainder,h,hq]
    exact le_add_of_nonneg_of_le hi (mul_le_mul h₁ h₃ vonMangoldt_nonneg h₀)
  have h₃ : vonMangoldt x ≤ remainder x + remainder (n-x) := by
    have he : remainder x=vonMangoldt x := ite_eq_right h
    rw [←he];exact le_add_of_nonneg_right (hr _)
  rw [mul_comm (vonMangoldt x)]
  exact le_add_of_nonneg_of_le hi (mul_le_mul h₂ h₃ vonMangoldt_nonneg h₀)

theorem bridge_sum {k n : ℕ} (hn : 2^k≤n) :
    convolution k n ≤ ((pairs k n).card+4*√(n:ℝ))*(log n)^2 := by
  have hn' : 1≤n := (show 0<2^k by positivity).trans_le hn
  have rg (x : ℕ) (h : x∈window k) : 0<x ∧ x<n := by
    obtain ⟨hl,hu⟩ := mem_Ico.mp h
    omega
  have h₁ := higher hn' (S:=window k) (fun x hx =>
    mem_Ioc.mpr ⟨(rg x hx).1,(rg x hx).2.le⟩)
  let f := fun x => n-x
  have hs : (window k).image f ⊆ Ioc 0 n := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    have := rg _ hx
    apply mem_Ioc.mpr;unfold f;omega
  have h₂ := higher hn' hs
  have hf : Set.InjOn f (window k:Set ℕ) := by
    intro x hx y hy he
    have hx' := rg x hx
    have hy' := rg y hy
    unfold f at he;omega
  rw [sum_image hf] at h₂
  have he : (window k).filter (fun x => x∈pairs k n) = pairs k n := by
    ext x
    refine mem_filter.trans (and_iff_right_of_imp ?_)
    intro hh
    obtain ⟨hr,hl,_⟩ := mem_filter.mp hh
    exact mem_Ico.mpr ⟨hl,mem_range.mp hr⟩
  refine (sum_le_sum (fun x hx => point hn hx)).trans ?_
  rw [sum_add_distrib,←sum_filter,he,sum_const,nsmul_eq_mul,←mul_sum,sum_add_distrib]
  unfold f at h₂
  linarith only [mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (log_natCast_nonneg n)]

#print axioms higher
#print axioms point
#print axioms bridge_sum
end
end GN53.Arc
