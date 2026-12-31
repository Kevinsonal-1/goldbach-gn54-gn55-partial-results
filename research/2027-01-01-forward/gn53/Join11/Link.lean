import Aggregate
open AnalyticNumberTheory.PrimeDistribution Finset Real
open GN53.Packets.Chen
open scoped Classical
noncomputable section
namespace GN53.ChenMean
set_option maxHeartbeats 1400000

def budget (C : ℝ) (A H X U Q z : ℕ) (a : ℕ → ℂ) :=
  cost C A H X U Q + loss a Q X U z

/-- The full moving-window estimate with a modulus-independent main term. -/
theorem weighted_window (A H : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {X Y U Q n z : ℕ}, 2 ≤ U → 1 ≤ log U → U ≤ Y → Y ≤ X → 1 ≤ Q →
    0 < z → z^8 < n →
    ∀ a : ℕ → ℂ, (∀ i, ‖a i‖ ≤ 1) → (∀ i, a i ≠ 0 → Wide n i) →
    ∀ r : ℕ → ℕ, (∀ q ∈ Icc 1 Q, (r q).Coprime q) →
    ∑ q ∈ Icc 1 Q, ‖(ap a X U q (r q) - ap a Y U q (r q)) -
      (q.totient:ℂ)⁻¹ * (actualMass a X U - actualMass a Y U)‖ ≤
      budget C A H X U Q z a + budget C A H Y U Q z a := by
  obtain ⟨C,hC,h⟩ := window_bv A H
  refine ⟨C,hC,?_⟩
  intro X Y U Q n z hu hl hy hx hq h₀ hz a ha hm r hr
  have h₁ := h hu hl hy hx hq a ha r hr
  have h₂ := principal_sum (Q:=Q) (by omega : 1 ≤ U) (hy.trans hx) ha hm hz h₀
  have h₃ := principal_sum (Q:=Q) (by omega : 1 ≤ U) hy ha hm hz h₀
  unfold budget
  rw [add_add_add_comm]
  refine le_trans ?_ (add_le_add h₁ (add_le_add h₂ h₃))
  rw [←sum_add_distrib,←sum_add_distrib]
  apply sum_le_sum
  intro q _
  have he : ap a X U q (r q) - ap a Y U q (r q) -
      (q.totient:ℂ)⁻¹ * (actualMass a X U - actualMass a Y U) =
      residual a X U q (r q) - residual a Y U q (r q) +
        ((q.totient:ℂ)⁻¹ * (box a col X U q 1 - actualMass a X U) -
         (q.totient:ℂ)⁻¹ * (box a col Y U q 1 - actualMass a Y U)) := by
    unfold residual
    ring
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sub_le _ _).trans ?_))
  simp only [norm_mul,norm_inv,Complex.norm_natCast]
  exact le_rfl

/-- The reduced residue can be taken to be n on every modulus used in the sieve. -/
theorem chen_ap (A H : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {X Y U Q n z : ℕ}, 2 ≤ U → 1 ≤ log U → U ≤ Y → Y ≤ X → 1 ≤ Q →
    0 < z → z^8 < n →
    ∀ a : ℕ → ℂ, (∀ i, ‖a i‖ ≤ 1) → (∀ i, a i ≠ 0 → Wide n i) →
    ∑ q ∈ Icc 1 Q with n.Coprime q, ‖(ap a X U q n - ap a Y U q n) -
      (q.totient:ℂ)⁻¹ * (actualMass a X U - actualMass a Y U)‖ ≤
      budget C A H X U Q z a + budget C A H Y U Q z a := by
  obtain ⟨C,hC,h⟩ := weighted_window A H
  refine ⟨C,hC,?_⟩
  intro X Y U Q n z hu hl hy hx hq h₀ hz a ha hm
  let r := fun q : ℕ => if n.Coprime q then n else 1
  have hr : ∀ q ∈ Icc 1 Q, (r q).Coprime q := by
    intro q _
    unfold r
    split
    · assumption
    exact Nat.coprime_one_left _
  refine le_trans ?_ (h hu hl hy hx hq h₀ hz a ha hm r hr)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (filter_subset (fun q => n.Coprime q) (Icc 1 Q)) (fun _ _ _ => norm_nonneg _))
  exact le_of_eq (sum_congr rfl fun q hq' => by
    have hh : n.Coprime q := (mem_filter.mp hq').2
    rw [show r q = n from ite_eq_left hh])

#print axioms weighted_window
#print axioms chen_ap
end GN53.ChenMean
