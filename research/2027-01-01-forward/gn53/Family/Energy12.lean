import Weight12
namespace GN53.Arc
open Finset
open scoped Classical
set_option maxHeartbeats 1800000
variable {k : ℕ} {A D : Finset ℕ} {U : ℕ → Finset ℕ}

lemma mass (hd : ∀ d∈D,0<d ∧ d≤2^k) :
    ∑ d∈D,W d ≤ D.card*V k := by
  have hh (d : ℕ) (h : d∈D) : W d ≤ V k :=
    (Nat.pow_le_pow_left (by decide : 4≤5) _).trans (modest (hd d h).1 (hd d h).2)
  exact (sum_le_sum hh).trans_eq (by simp)

lemma energy (ha : ∀ x∈A,x ≤ 2^k) (hd : ∀ d∈D,0<d ∧ d≤2^k ∧ Squarefree d)
    (hu : ∀ d∈D, U d ⊆ A) (hr : ∀ d∈D,∀ x∈U d,∀ y∈U d,x%d=y%d) :
    ∑ d∈D,W d*(U d).card^2 ≤ A.card*((D.card+A.card)*V k) := by
  let F := fun x y d => if x∈U d ∧ y∈U d then W d else 0
  have h₁ (d : ℕ) (h : d∈D) : W d*(U d).card^2=∑ x∈A, ∑ y∈A,F x y d := by
    have hh : A.filter (fun x => x∈U d) = U d := by
      ext x
      exact mem_filter.trans (and_iff_right_of_imp (fun hx => hu d h hx))
    have he (x : ℕ) : (∑ y∈A,F x y d) =
        if x∈U d then (U d).card*W d else 0 := by
      by_cases hx : x∈U d
      · simp only [F,hx,true_and,ite_true,←sum_filter,hh,sum_const,smul_eq_mul]
      simp [F,hx]
    simp_rw [he]
    rw [←sum_filter,hh,sum_const,smul_eq_mul]
    ring
  have h₂ (x y : ℕ) (hx : x∈A) (hy : y∈A) :
      ∑ d∈D,F x y d ≤ (if x=y then D.card*V k else 0)+V k := by
    unfold F
    rw [←sum_filter]
    split
    · refine le_add_right ((sum_le_sum_of_subset (filter_subset _ _)).trans
        (mass (fun d h => ⟨(hd d h).1,(hd d h).2.1⟩)))
    rename_i hne
    rw [zero_add]
    apply weighted (m:=Nat.dist x y)
    · exact Nat.dist_pos_of_ne hne
    · have hx₁ := ha _ hx
      have := ha _ hy
      unfold Nat.dist;omega
    · exact fun d h => (hd d (mem_filter.mp h).1).2.2
    intro d h
    obtain ⟨h₀,hx',hy'⟩ := mem_filter.mp h
    have he := hr d h₀ x hx' y hy'
    rcases le_total x y with hle|hle
    · rw [Nat.dist_eq_sub_of_le hle]
      exact (Nat.modEq_iff_dvd' hle).mp he
    rw [Nat.dist_comm,Nat.dist_eq_sub_of_le hle]
    exact (Nat.modEq_iff_dvd' hle).mp he.symm
  rw [sum_congr rfl h₁,sum_comm]
  refine (sum_le_sum (g:=fun _ => (D.card+A.card)*V k) ?_).trans_eq (by simp)
  intro x hx
  rw [sum_comm]
  refine (sum_le_sum (fun y hy => h₂ x y hx hy)).trans_eq ?_
  have he : A.filter (fun y => x=y)={x} := by
    ext y
    simp only [mem_filter,mem_singleton]
    exact ⟨fun h => h.2.symm,fun h => ⟨h.symm ▸ hx,h.symm⟩⟩
  rw [sum_add_distrib,←sum_filter,he,sum_singleton,sum_const,smul_eq_mul,add_mul]

lemma ap_square (ha : ∀ x∈A,x ≤ 2^k) (hd : ∀ d∈D,0<d ∧ d≤2^k ∧ Squarefree d)
    (hu : ∀ d∈D, U d ⊆ A) (hr : ∀ d∈D,∀ x∈U d,∀ y∈U d,x%d=y%d) :
    (∑ d∈D,W d*(U d).card)^2 ≤ D.card*V k*(A.card*((D.card+A.card)*V k)) := by
  let f := fun d : ℕ => 2^d.primeFactors.card
  let g := fun d => f d*(U d).card
  have h₀ (d : ℕ) : f d ^2=W d := by unfold f W;rw [pow_right_comm];rfl
  have h₁ (d : ℕ) : g d ^2=W d*(U d).card^2 := by unfold g;rw [mul_pow,h₀]
  have h₂ (d : ℕ) : f d*g d=W d*(U d).card := by unfold g;rw [←mul_assoc,←sq,h₀]
  have hc := sum_mul_sq_le_sq_mul_sq D f g
  simp_rw [h₁,h₂,h₀] at hc
  exact hc.trans (Nat.mul_le_mul (mass (fun d h => ⟨(hd d h).1,(hd d h).2.1⟩))
    (energy ha hd hu hr))

#print axioms mass
#print axioms energy
#print axioms ap_square
end GN53.Arc
