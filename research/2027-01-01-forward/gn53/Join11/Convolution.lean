import Small
open AnalyticNumberTheory.PrimeDistribution Finset Real
open scoped Classical ArithmeticFunction.vonMangoldt
noncomputable section
namespace GN53.ChenMean
set_option maxHeartbeats 1300000

def minor (C : ℝ) (A X U Q : ℕ) :=
  2*(C/(log U)^A)*volume X U + 2*charge Q X*((X/U:ℕ):ℝ)

def major (R : ℝ) (X U Q : ℕ) :=
  4096*(1+log Q)*(1+log X)^6*((X:ℝ)/R + Q*√X + X/√U)

def cost (C : ℝ) (A H X U Q : ℕ) :=
  (∑ m ∈ Icc 1 Q, (m.totient:ℝ)⁻¹) *
    (major ((log U)^H) X U Q + (log U)^H * minor C A X U Q)

theorem nonprincipal (A H : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {X U Q : ℕ}, 2 ≤ U → 1 ≤ log U → U ≤ X → 1 ≤ Q →
    ∀ a : ℕ → ℂ, (∀ i, ‖a i‖ ≤ 1) →
    (∑ q ∈ Icc 1 Q, (q.totient:ℝ)⁻¹ * other a col X U q) ≤ cost C A H X U Q := by
  obtain ⟨C,hC,hs⟩ := small_box A H
  refine ⟨C,hC,?_⟩
  intro X U Q hu hl hx hq a ha
  unfold cost
  apply aggregate
  intro m hm
  let R := (log U)^H
  let S := (Icc 2 Q).filter (fun d : ℕ => ¬ R < (d:ℝ))
  have hR : 0 < R := pow_pos (by linarith) _
  have hc : 0 ≤ charge Q X := mul_nonneg (div_nonneg
    (log_nonneg (by exact_mod_cast (Nat.mul_pos hq hq))) (log_pos one_lt_two).le)
    (log_nonneg (by exact_mod_cast (show 1 ≤ X by omega)))
  have hL : 0 ≤ log U := by linarith
  have hv : 0 ≤ volume X U := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hmi : 0 ≤ minor C A X U Q := by unfold minor; positivity
  have hr : ∀ i, ‖mask m a i‖ ≤ 1 := by
    intro i
    unfold mask
    split
    · exact ha i
    · simp
  have hb : ∀ i, ‖mask m col i‖ ≤ log i := by
    intro i
    unfold mask col
    split
    · rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact ArithmeticFunction.vonMangoldt_le_log
    · rw [norm_zero]
      by_cases hi : i = 0
      · simp [hi]
      exact log_nonneg (by exact_mod_cast (show 1 ≤ i by omega))
  rw [← sum_filter_add_sum_filter_not (Icc 2 Q) (fun d : ℕ => R < (d:ℝ))]
  refine add_le_add (sum_largeConductor_masked_le hr hb (by omega) (by omega) hq hR) ?_
  have hcard : (S.card:ℝ) ≤ R := by
    have hsub : S ⊆ Icc 1 ⌊R⌋₊ := by
      intro d hd
      obtain ⟨hi,h⟩ := mem_filter.mp hd
      exact mem_Icc.mpr ⟨le_trans (by decide : 1 ≤ 2) (mem_Icc.mp hi).1,
        Nat.le_floor (le_of_not_gt h)⟩
    have h : S.card ≤ ⌊R⌋₊ := (card_le_card hsub).trans (by simp [Nat.card_Icc])
    exact (Nat.cast_le.mpr h).trans (Nat.floor_le hR.le)
  refine le_trans (b:=∑ _d ∈ S, minor C A X U Q) ?_ ?_
  · apply sum_le_sum
    intro d hd
    obtain ⟨hi,h⟩ := mem_filter.mp hd
    have hd₁ := (mem_Icc.mp hi).1
    have : NeZero d := ⟨by omega⟩
    have htot : 0 < (d.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < d)
    rw [inv_mul_le_iff₀ htot]
    let P := (univ : Finset (DirichletCharacter ℂ d)).filter (·.IsPrimitive)
    have hp : P.card ≤ d.totient := by
      have ht := card_le_univ P
      rwa [Fintype.card_eq_nat_card,DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity] at ht
    refine le_trans (b:=∑ _ψ ∈ P, minor C A X U Q) ?_ ?_
    · exact sum_le_sum fun ψ hψ => hs hu hl hx hm hi (le_of_not_gt h) a ha ψ (mem_filter.mp hψ).2
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hp) hmi
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hcard hmi

#print axioms nonprincipal
end GN53.ChenMean
