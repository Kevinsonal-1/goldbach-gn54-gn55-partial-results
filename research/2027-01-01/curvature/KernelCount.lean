import Mathlib
namespace CurvatureKernel
open Finset
open scoped Classical

/-- For fixed earlier history, S is the set of currently possible points,
    E the forbidden residues and f the zero-curvature prediction.
    A nonzero curvature selects exactly the good residues other than f(x). -/
theorem oneStep {α : Type*} [Fintype α] [DecidableEq α]
    (S E : Finset α) (f : α → α) (hf : Function.Injective f)
    (he : E.card < Fintype.card α) :
    (∑ x ∈ S, (Eᶜ.erase (f x)).card) ≤
       S.card * (Fintype.card α - E.card - 1) + E.card := by
  let T := S.filter (fun x => f x ∈ E)
  have hT : T.card ≤ E.card := by
    rw [← card_image_of_injective T hf]
    refine card_le_card ?_
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp hx).2
  have hsum : (∑ x ∈ S, if f x ∈ E then 1 else 0) = T.card := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  calc
    _ = ∑ x ∈ S, (Fintype.card α - E.card - 1 + if f x ∈ E then 1 else 0) := by
      refine sum_congr rfl ?_
      intro x _
      by_cases hx : f x ∈ E
      · have hn : f x ∉ Eᶜ := by simpa
        rw [erase_eq_of_notMem hn, card_compl, ite_eq_left hx]
        omega
      · have hn : f x ∈ Eᶜ := mem_compl.mpr hx
        rw [card_erase_of_mem hn, card_compl, ite_eq_right hx, add_zero]
    _ ≤ _ := by rw [sum_add_distrib, hsum, sum_const, smul_eq_mul]; omega

/-- Real-valued version of the conditional factor. A cardinality
    advantage for the next step has probability at most a/(p-3). -/
theorem conditional (p a s : ℝ) (hp : 5 ≤ p) (ha : 0 ≤ a) (hs : p-3 ≤ s) :
    (s*(p-a-1)+a)/(s*(p-1)) ≤
        1-a/(p-1)+a/((p-1)*(p-3)) := by
  have hu : 0 < p-1 := by linarith
  have hv : 0 < p-3 := by linarith
  have hw : 0 < s := by linarith
  have ht : 0 ≤ a*(s-(p-3)) := mul_nonneg ha (sub_nonneg.mpr hs)
  field_simp
  linarith only [ht]

theorem prediction {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (x : ZMod p) :
    Function.Injective (fun y : ZMod p => 2*y-x) := by
  have hn : (2 : ZMod p) ≠ 0 := by
    have h : ((2 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact fun hd => (by omega : ¬p ≤ 2) (Nat.le_of_dvd (by decide) hd)
    simpa using h
  intro y z hy
  exact mul_left_cancel₀ hn (sub_left_inj.mp hy)
#print axioms oneStep
#print axioms conditional
#print axioms prediction
end CurvatureKernel
