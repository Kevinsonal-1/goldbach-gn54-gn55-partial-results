import Resolve
/- GN53. Low slots are resolved with GN53.General.Sparse.resolve.
   High slots are filled in order after discarding vertices with excessive
   forward degree. This deterministic step does not assume independence. -/
namespace GN53.General.Sparse.Quad
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

variable (C : ℕ → ℕ → Prop) (A : ℕ → Finset ℕ) (μ : ℕ → ℝ) {L d : ℕ}

def viable (C : ℕ → ℕ → Prop) (A : ℕ → Finset ℕ) (μ : ℕ → ℝ)
    (L d i : ℕ) : Finset ℕ :=
  (A i).filter fun x => ∀ j < d, L ≤ j → i < j →
    (∑ y ∈ A j, edge C x y) ≤ μ j / (4*d)

lemma clean_count (i : ℕ)
    (hv : μ i / 2 < (A i).card)
    (hw : ((A i \ viable C A μ L d i).card : ℝ) < μ i / 4) :
    μ i / 4 < (viable C A μ L d i).card := by
  have hsub : viable C A μ L d i ⊆ A i := filter_subset _ _
  have hh : ((A i \ viable C A μ L d i).card : ℝ) +
      (viable C A μ L d i).card = (A i).card := by
    exact_mod_cast card_sdiff_add_card_eq_card hsub
  linarith

lemma low_energy (hL : L ≤ d) (hm : ∀ i < d, 0 < μ i)
    (hn : ∀ i < d, μ i / 4 < (viable C A μ L d i).card)
    (he : (∑ j ∈ range L, ∑ i ∈ range j,
      16 * count C (A i) (A j) / (μ i * μ j)) < 1) :
    energy C (viable C A μ L d) L < 1 := by
  apply lt_of_le_of_lt _ he
  unfold energy
  refine sum_le_sum fun j hj => sum_le_sum fun i hi => ?_
  have hjd := lt_of_lt_of_le (mem_range.mp hj) hL
  have hid := lt_trans (mem_range.mp hi) hjd
  have hsub (r : ℕ) : viable C A μ L d r ⊆ A r := filter_subset _ _
  have hc : count C (viable C A μ L d i) (viable C A μ L d j) ≤ count C (A i) (A j) := by
    unfold count
    refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg (hsub i)
      (fun _ _ _ => sum_nonneg fun _ _ => edge_nonneg C _ _))
    exact fun _ _ => sum_le_sum_of_subset_of_nonneg (hsub j) (fun _ _ _ => edge_nonneg C _ _)
  have hmi := hm i hid
  have hmj := hm j hjd
  have hvi := hn i hid
  have hvj := hn j hjd
  have hpi : 0 < ((viable C A μ L d i).card : ℝ) := lt_trans (by positivity) hvi
  have hpj : 0 < ((viable C A μ L d j).card : ℝ) := lt_trans (by positivity) hvj
  unfold density
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have ht := mul_le_mul hvi.le hvj.le (by positivity) hpi.le
  have hu := mul_le_mul_of_nonneg_left ht (count_nonneg C (A i) (A j))
  linarith [mul_le_mul_of_nonneg_right hc (mul_nonneg hmi.le hmj.le)]

lemma next_point {j : ℕ} (hj : j < d) (hl : L ≤ j)
    (hn : μ j / 4 < (viable C A μ L d j).card)
    (hm : 0 < μ j) {x : ℕ → ℕ} (hx : ∀ i < j, x i ∈ viable C A μ L d i) :
    ∃ y ∈ viable C A μ L d j, ∀ i < j, edge C (x i) y < 1 := by
  have hs : (∑ y ∈ viable C A μ L d j, ∑ i ∈ range j, edge C (x i) y) ≤ μ j / 4 := by
    rw [sum_comm]
    have hu : (∑ i ∈ range j, ∑ y ∈ viable C A μ L d j, edge C (x i) y)
        ≤ ∑ _i ∈ range j, μ j / (4*d) := by
      refine sum_le_sum fun i hi => ?_
      have hi' := mem_range.mp hi
      have hv := (mem_filter.mp (hx i hi')).2 j hj hl hi'
      exact le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun _ _ _ => edge_nonneg C _ _)) hv
    refine hu.trans ?_
    rw [sum_const,card_range,nsmul_eq_mul]
    have hd : 0 < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hle : (j : ℝ) ≤ d := by exact_mod_cast hj.le
    field_simp
    nlinarith
  by_contra! h
  have h' : ∑ _y ∈ viable C A μ L d j, (1:ℝ) ≤
      ∑ y ∈ viable C A μ L d j, ∑ i ∈ range j, edge C (x i) y := by
    refine sum_le_sum fun y hy => ?_
    obtain ⟨i,hi,ht⟩ := h y hy
    exact ht.trans (single_le_sum (f:=fun i => edge C (x i) y)
      (fun _ _ => edge_nonneg C _ _) (mem_range.mpr hi))
  have h'' := h'.trans hs
  simp only [sum_const,nsmul_eq_mul,mul_one] at h''
  exact (not_lt.mpr h'') hn

theorem prune_greedy (hL : L ≤ d) (hm : ∀ i < d, 0 < μ i)
    (hv : ∀ i < d, μ i / 2 < (A i).card)
    (hw : ∀ i < d, ((A i \ viable C A μ L d i).card : ℝ) < μ i / 4)
    (he : (∑ j ∈ range L, ∑ i ∈ range j,
      16 * count C (A i) (A j) / (μ i * μ j)) < 1) :
    ∃ x : ℕ → ℕ, (∀ i < d, x i ∈ A i) ∧
      ∀ i < d, ∀ j < d, i ≠ j → x i ≠ x j → ¬ C (x i) (x j) := by
  have hn (i : ℕ) (hi : i < d) := clean_count C A μ i (hv i hi) (hw i hi)
  have ha (i : ℕ) (hi : i < L) : 0 < (viable C A μ L d i).card := by
    have hi' := hi.trans_le hL
    have hmi := hm i hi'
    have hp : 0 < ((viable C A μ L d i).card : ℝ) := lt_trans (by positivity) (hn i hi')
    exact_mod_cast hp
  have go (t : ℕ) (ht : L ≤ t) (hd : t ≤ d) :
      ∃ x : ℕ → ℕ, (∀ i < t, x i ∈ viable C A μ L d i) ∧
        ∀ i < t, ∀ j < t, i ≠ j → x i ≠ x j → ¬ C (x i) (x j) := by
    induction t, ht using Nat.le_induction with
    | base => exact resolve C _ L ha (low_energy C A μ hL hm hn he)
    | succ t ht ih =>
      obtain ⟨x,hx,hc⟩ := ih (by omega)
      obtain ⟨y,hy,hy'⟩ := next_point C A μ hd ht (hn t hd) (hm t hd) hx
      refine ⟨Function.update x t y,?_,?_⟩
      · intro i hi
        by_cases h : i = t
        · subst i
          simpa using hy
        rw [Function.update_of_ne h]
        exact hx i (by omega)
      · intro i hi j hj hij hxy hbad
        by_cases hit : i = t
        · subst i
          rw [Function.update_self,Function.update_of_ne hij.symm] at hxy hbad
          simpa [edge,hxy.symm,hbad] using hy' j (by omega)
        by_cases hjt : j = t
        · subst j
          rw [Function.update_self,Function.update_of_ne hij] at hxy hbad
          simpa [edge,hxy,hbad] using hy' i (by omega)
        rw [Function.update_of_ne hit,Function.update_of_ne hjt] at hxy hbad
        exact hc i (by omega) j (by omega) hij hxy hbad
  obtain ⟨x,hx,hc⟩ := go d hL le_rfl
  exact ⟨x,fun i hi => (mem_filter.mp (hx i hi)).1,hc⟩

#print axioms prune_greedy
end
end GN53.General.Sparse.Quad
