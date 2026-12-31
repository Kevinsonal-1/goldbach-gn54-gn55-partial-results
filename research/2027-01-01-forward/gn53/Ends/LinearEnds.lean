import SharpGreedy

/- The deterministic sections of the conflict theorem. Vertices are indexed
   by natural numbers. No measure, GCD sum or candidate supply is assumed
   implicitly. This file does not assert the full probabilistic statement. -/
namespace GN53.General.Sparse.Sharp
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

theorem sharp_choice (C : ℕ → ℕ → Prop) (A : ℕ → Finset ℕ) (μ : ℕ → ℝ)
    {L d : ℕ} (hd : 4 ≤ d) (hL : L ≤ d) (hm : ∀ i < d, 0 < μ i)
    (rate : ℝ) (hr : rate = 1 / ((d:ℝ)-1+1/d) + 1/(d:ℝ)^4)
    (hn : ∀ i < d, μ i / 4 < (viable rate C A μ L d i).card)
    (ht : ∀ j < d, L ≤ j → (1-2/(d:ℝ)^4)*μ j <
      (viable rate C A μ L d j).card)
    (he : (∑ j ∈ range L, ∑ i ∈ range j,
      16 * count C (A i) (A j) / (μ i * μ j)) < 1) :
    ∃ x : ℕ → ℕ, (∀ i < d, x i ∈ A i) ∧
      ∀ i < d, ∀ j < d, i ≠ j → x i ≠ x j → ¬ C (x i) (x j) := by
  refine prune_greedy rate C A μ hL hm hn ?_ he
  intro j hj hLj
  have h4 : 4 ≤ (d:ℝ) := by exact_mod_cast hd
  have hd' : 0 < (d:ℝ) := by linarith
  have hr' : 0 ≤ rate := by
    rw [hr]
    have hden : 0 < (d:ℝ) - 1 + 1/d := by have := one_div_pos.mpr hd'; linarith
    positivity
  have hji : (j:ℝ)+1 ≤ d := by exact_mod_cast hj
  have hl := last_margin h4
  rw [←hr] at hl
  rw [←mul_assoc]
  have hp := hm j hj
  exact lt_trans (mul_lt_mul_of_pos_right
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith : (j:ℝ) ≤ d-1) hr') hl) hp)
    (ht j hj hLj)

-- A graph on (d-1)(Δ+1) vertices, each fibre a clique of size Δ+1.
def sameBlock {d Δ : ℕ} (x y : Fin (d-1) × Fin (Δ+1)) :=
  x ≠ y ∧ x.1 = y.1

theorem degree_block {d Δ : ℕ} (x : Fin (d-1) × Fin (Δ+1)) :
    (univ.filter fun y => sameBlock (d:=d) (Δ:=Δ) x y).card ≤ Δ := by
  let U := univ.filter fun y => sameBlock (d:=d) (Δ:=Δ) x y
  have inj : Set.InjOn Prod.snd (U : Set (Fin (d-1) × Fin (Δ+1))) := by
    intro y hy z hz eq
    exact Prod.ext ((mem_filter.mp hy).2.2.symm.trans (mem_filter.mp hz).2.2) eq
  have sub : U.image Prod.snd ⊆ univ.erase x.2 := by
    intro a ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ha
    have h := (mem_filter.mp hy).2
    exact mem_erase.mpr ⟨fun h' => h.1 (Prod.ext h.2 h'.symm),mem_univ _⟩
  have hc := card_le_card sub
  rw [card_image_of_injOn inj,card_erase_of_mem (mem_univ _)] at hc
  simpa [U] using hc

theorem no_block_choice {d Δ : ℕ} (hd : 2 ≤ d)
    (x : Fin d → Fin (d-1) × Fin (Δ+1)) (hi : Function.Injective x)
    (hn : ∀ i j, i ≠ j → ¬sameBlock (d:=d) (Δ:=Δ) (x i) (x j)) : False := by
  have hh : Function.Injective (fun i => (x i).1) := by
    intro i j eq
    by_contra h
    exact hn i j h ⟨fun h' => h (hi h'),eq⟩
  have ht := Fintype.card_le_of_injective _ hh
  simp only [Fintype.card_fin] at ht
  omega

theorem mark_zero {d : ℕ} (x : Fin d → ℝ) (a c : Fin d → ℤ) {u : ℝ}
    (hu : |u| ≤ 1/4)
    (he : (∑ i, |(c i:ℝ)| * |(a i:ℝ) - u*x i|) ≤ 1/4)
    (hs : |∑ i, (c i:ℝ)*x i| < 1) :
    ∑ i, c i * a i = 0 := by
  have he' : |∑ i, (c i:ℝ) * ((a i:ℝ) - u*x i)| ≤ 1/4 := by
    refine le_trans (abs_sum_le_sum_abs _ _) ?_
    simpa only [abs_mul] using he
  have ht : |u*(∑ i, (c i:ℝ)*x i)| ≤ 1/4 := by
    rw [abs_mul]
    nlinarith [abs_nonneg u]
  have hid : ((∑ i, c i * a i : ℤ) : ℝ) =
      (∑ i, (c i:ℝ) * ((a i:ℝ) - u*x i)) + u*(∑ i, (c i:ℝ)*x i) := by
    push_cast
    rw [Finset.mul_sum, ←Finset.sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have hh : |((∑ i, c i * a i : ℤ) : ℝ)| < 1 := by
    rw [hid]
    exact lt_of_le_of_lt (abs_add_le _ _) (by linarith)
  have h : |∑ i, c i * a i| < (1:ℤ) := by exact_mod_cast hh
  have := abs_lt.mp h
  omega

#print axioms sharp_choice
#print axioms degree_block
#print axioms no_block_choice
#print axioms mark_zero
end
end GN53.General.Sparse.Sharp

