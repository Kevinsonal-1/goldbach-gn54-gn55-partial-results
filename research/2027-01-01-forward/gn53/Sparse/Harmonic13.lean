import Fiber13
namespace GN53.Sweep
open Real Finset Filter GN53.ChenGrid
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 4000

def ThetaBands (n : ℕ) := ∀ i : ℕ, 0 < i → harmonic (primes n i) ≤ (100001/100000)/i

variable {n j : ℕ} {X : Finset ℕ}

lemma tally (hn : 0<log n) (h : ∀ x∈X,UnitTerm n j x) :
    ∑ x∈X,(levelBin n x:ℝ)*(1/(x:ℝ)) ≤
      ∑ i∈Icc 3072 j,∑ p∈primes n i,((i:ℝ)+1)*harmonic (row p X) := by
  let P := n.primesLE.filter fun p => levelBin n p∈Icc 3072 j
  have hsub (x : ℕ) (hx : x∈X) : x.primeFactors ⊆ P := by
    intro p hp
    have hh := split_term hn (h _ hx) hp
    have hm := Nat.mem_primeFactors.mp hp
    exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr
      ⟨(Nat.le_of_dvd (by omega) hm.2.1).trans (h _ hx).top,hm.1⟩,mem_Icc.mpr ⟨hh.1,hh.2.1⟩⟩
  have h₁ (x : ℕ) (hx : x∈X) :
      (levelBin n x:ℝ)*(1/(x:ℝ)) ≤
      ∑ p∈P,code n p*(if p∈x.primeFactors then 1/(x:ℝ) else 0) := by
    have he : P.filter (fun p => p∈x.primeFactors)=x.primeFactors := by
      ext p;exact mem_filter.trans (and_iff_right_of_imp (fun hp => hsub _ hx hp))
    simp_rw [mul_ite,mul_zero]
    rw [←sum_filter,he,←sum_mul]
    exact mul_le_mul_of_nonneg_right (charge hn (h _ hx)) (by positivity)
  refine (sum_le_sum h₁).trans ?_
  rw [sum_comm]
  have hm (p : ℕ) (hp : p∈P) : levelBin n p∈Icc 3072 j := (mem_filter.mp hp).2
  rw [←sum_fiberwise_of_maps_to hm]
  apply sum_le_sum
  intro i hi
  have he : P.filter (fun p => levelBin n p=i)=primes n i := by
    ext p
    simp only [P,primes,mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.symm ▸ hi⟩,h.2⟩⟩
  rw [he]
  exact le_of_eq (sum_congr rfl fun p hp => by
    rw [←mul_sum,←sum_filter,code,(mem_filter.mp hp).2];rfl)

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
  unfold harmonic
  rw [mul_sum,sum_mul]
  apply sum_le_sum
  intro p hp
  obtain ⟨hm,he⟩ := mem_filter.mp hp
  have hr := one_row hn h (Nat.mem_primesLE.mp hm).2 (ih _ (by omega))
  rw [he] at hr
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hr (by positivity)

theorem upper (hn : 0<log n) (hd : ThetaBands n) (hj : j≤21504) : Bound n j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro X h
    by_cases h₀ : 3072≤j
    · have hw (i : ℕ) (hi : i<j) := ih i hi (by omega)
      have hs := add_le_add (early h hw) (cycle hn hd h h₀ hw)
      apply le_of_mul_le_mul_left _ (by exact_mod_cast (show 0<j by omega) : (0:ℝ)<j)
      refine le_trans ?_ (hs.trans (margin h₀ hj))
      unfold harmonic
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
    rw [he,harmonic,sum_empty]
    exact slope_pos _

theorem harmonic_budget :
    ∀ᶠ n : ℕ in atTop,∀ X : Finset ℕ, (∀ x∈X,UnitTerm n 21504 x) → harmonic X ≤ 364/100 := by
  filter_upwards [density,eventually_ge_atTop (2:ℕ)] with n hd hn X hx
  refine (upper (log_pos (by exact_mod_cast (show 1<n from hn) : (1:ℝ)<n)) hd le_rfl X hx).trans ?_
  norm_num [slope]

#print axioms tally
#print axioms cycle
#print axioms upper
#print axioms harmonic_budget
end
end GN53.Sweep
