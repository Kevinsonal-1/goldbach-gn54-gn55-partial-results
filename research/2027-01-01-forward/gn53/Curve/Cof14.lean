import Curve14
namespace GN53.Narrow
open Real Finset GN53.ChenGrid
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 6000

open GN53.Sweep (harmonic row UnitTerm split_term)
lemma budget {j : ℕ} (hj : 3072≤j) :
    ∑ i∈Icc 3072 j, (1+slope (j-i))=(j-3071:ℕ)+pre (j-3071) := by
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,Nat.card_Icc,
    show j+1-3072=j-3071 by omega]
  refine congrArg (fun x:ℝ => ((j-3071:ℕ):ℝ)+x) ?_
  unfold pre
  apply sum_bij' (fun i _ => j-i) (fun i _ => j-i)
  · intro i h
    have := mem_Icc.mp h
    exact mem_range.mpr (by omega)
  · intro i h
    have := mem_range.mp h
    exact mem_Icc.mpr (by omega)
  · intro i h
    have := mem_Icc.mp h
    omega
  · intro i h
    have := mem_range.mp h
    omega
  · intro i _;rfl

def Bound (n j : ℕ) := ∀ X : Finset ℕ, (∀ x∈X,UnitTerm n j x) → harmonic X ≤ slope j
variable {n j p : ℕ} {X : Finset ℕ}

lemma one_row (hn : 0<log n) (h : ∀ x∈X,UnitTerm n j x) (_hp : Nat.Prime p)
    (ih : Bound n (j-levelBin n p)) :
    harmonic (row p X) ≤ (1/(p:ℝ))*(1+slope (j-levelBin n p)) := by
  let f := fun x => x/p
  let A := row p X
  let U := A.image f
  have he (x : ℕ) (hx : x∈A) : p*f x=x :=
    Nat.mul_div_cancel' (Nat.mem_primeFactors.mp (mem_filter.mp hx).2).2.1
  have hi : Set.InjOn f (A:Set ℕ) := by
    intro x hx y hy e
    exact (he _ hx).symm.trans ((congrArg (fun t => p*t) e).trans (he _ hy))
  have hU (x : ℕ) (hx : x∈U.erase 1) : UnitTerm n (j-levelBin n p) x := by
    obtain ⟨hne,hm⟩ := mem_erase.mp hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hm
    obtain ⟨ha,hp'⟩ := mem_filter.mp hu
    exact (split_term hn (h _ ha) hp').2.2.resolve_left hne
  have hs : harmonic U ≤ 1+slope (j-levelBin n p) := by
    by_cases h₁ : 1∈U
    · have h₂ := add_sum_erase U (fun x : ℕ => 1/(x:ℝ)) h₁
      simp only [Nat.cast_one,div_one] at h₂
      exact h₂.ge.trans (add_le_add le_rfl (ih _ hU))
    rw [erase_eq_of_notMem h₁] at hU
    exact (ih _ hU).trans (le_add_of_nonneg_left zero_le_one)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (by positivity))
  unfold GN53.Sweep.harmonic U
  rw [sum_image hi,mul_sum]
  exact (sum_congr (s₁:=A) (s₂:=A) rfl fun x hx => by
    rw [one_div,one_div,one_div,←mul_inv,←Nat.cast_mul,he x hx]).le

lemma early (h : ∀ x∈X,UnitTerm n j x)
    (ih : ∀ i<j,Bound n i) :
    ∑ x∈X,((j-levelBin n x:ℕ):ℝ)*(1/(x:ℝ)) ≤ pre j := by
  have h₁ (x : ℕ) (_hx : x∈X) : (range j).filter (fun i => levelBin n x ≤ i)=
      Ico (levelBin n x) j := by
    ext i
    simp [and_comm]
  have h₂ (x : ℕ) (hx : x∈X) : ((j-levelBin n x:ℕ):ℝ)*(1/(x:ℝ)) =
      ∑ i∈range j,if levelBin n x ≤ i then 1/(x:ℝ) else 0 := by
    rw [←sum_filter,h₁ _ hx,sum_const,nsmul_eq_mul,Nat.card_Ico]
  rw [sum_congr rfl h₂,sum_comm]
  apply sum_le_sum
  intro i hi
  rw [←sum_filter]
  apply ih i (mem_range.mp hi)
  intro x hx
  obtain ⟨ha,hb⟩ := mem_filter.mp hx
  have h' := h _ ha
  exact ⟨h'.pos,h'.top,h'.sq,hb,h'.rough⟩

#print axioms one_row
#print axioms early
end
end GN53.Narrow
