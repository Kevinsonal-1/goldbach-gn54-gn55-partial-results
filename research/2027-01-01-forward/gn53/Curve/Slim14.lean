import Cof14
namespace GN53.Narrow
open Real Finset Filter GN53.ChenGrid
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 4000

open GN53.Sweep (harmonic row UnitTerm split_term ThetaBands tally fee code)
variable {n j : ℕ} {X : Finset ℕ}

lemma cycle (hn : 0<log n) (hd : ThetaBands n) (h : ∀ x∈X,UnitTerm n j x)
    (hj : 3072≤j) (ih : ∀ i<j,Bound n i) :
    ∑ x∈X,(levelBin n x:ℝ)*(1/(x:ℝ)) ≤
      2501/2500*((j-3071:ℕ)+pre (j-3071)) := by
  refine (tally hn h).trans ?_
  rw [←budget hj,mul_sum]
  apply sum_le_sum
  intro i hi
  obtain ⟨hl,hu⟩ := mem_Icc.mp hi
  have hst : 0≤1+slope (j-i) := add_nonneg zero_le_one (slope_pos _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (hd i (by omega)) (by positivity : 0≤(i:ℝ)+1)).trans
      (fee hl)) hst)
  unfold GN53.Sweep.harmonic
  rw [mul_sum,sum_mul]
  apply sum_le_sum
  intro p hp
  obtain ⟨hm,he⟩ := mem_filter.mp hp
  have hr := one_row hn h (Nat.mem_primesLE.mp hm).2 (ih _ (by omega))
  rw [he] at hr
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hr (by positivity)

theorem upper (hn : 0<log n) (hd : ThetaBands n) (hj : j≤18432) : Bound n j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro X h
    by_cases h₀ : 3072≤j
    · have hw (i : ℕ) (hi : i<j) := ih i hi (by omega)
      have hs := add_le_add (early h hw) (cycle hn hd h h₀ hw)
      apply le_of_mul_le_mul_left _ (by exact_mod_cast (show 0<j by omega) : (0:ℝ)<j)
      refine le_trans ?_ (hs.trans (margin h₀ hj))
      unfold GN53.Sweep.harmonic
      rw [←sum_add_distrib,mul_sum]
      refine le_of_eq (sum_congr rfl fun x hx => ?_)
      rw [Nat.cast_sub (h x hx).idx,←add_mul,sub_add_cancel]
    have he : X=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨p,hp⟩ := Nat.exists_prime_and_dvd (h x hx).pos.ne'
      obtain ⟨hp,hd'⟩ := hp
      have h₁ := split_term hn (h x hx) (Nat.mem_primeFactors.mpr
        ⟨hp,hd',by have := (h x hx).pos;omega⟩)
      omega
    rw [he,GN53.Sweep.harmonic,sum_empty]
    exact slope_pos _

theorem harmonic_budget :
    ∀ᶠ n : ℕ in atTop,∀ X : Finset ℕ, (∀ x∈X,UnitTerm n 18432 x) → harmonic X ≤ 2971/1000 := by
  filter_upwards [density,eventually_ge_atTop (2:ℕ)] with n hd hn X hx
  refine (upper (log_pos (by exact_mod_cast (show 1<n from hn) : (1:ℝ)<n)) hd le_rfl X hx).trans ?_
  norm_num [slope]

#print axioms cycle
#print axioms upper
#print axioms harmonic_budget
end
end GN53.Narrow
