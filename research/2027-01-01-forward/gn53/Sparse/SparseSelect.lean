import HitEdges
namespace GN53.General.Sparse
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
variable {P : ℕ} [Fact (Nat.Prime P)]
variable (C : ℕ → ℕ → Prop) (A : ℕ → Finset ℕ) (T : ℕ → Finset (ZMod P))

def first (d : ℕ) (s : ZMod P × ZMod P) :=
  ∑ i ∈ range d, loss (A i) (T i) s
def second (d : ℕ) (s : ZMod P × ZMod P) :=
  ∑ j ∈ range d, ∑ i ∈ range j, risk C (A i) (A j) (T i) (T j) s

lemma first_bound {d : ℕ} (ha : ∀ i < d, ∀ x ∈ A i, x < P)
    (hw : ∀ i < d, 0 < wt (A i) (T i))
    (hb : ∑ i ∈ range d, (P:ℝ)/wt (A i) (T i) < 1/8) :
    ∑ s, first A T d s < (P:ℝ)^2 * (1/2) := by
  have hP : (0:ℝ) < P := by exact_mod_cast (Fact.out : Nat.Prime P).pos
  have h : 4*(∑ i ∈ range d, (P:ℝ)/wt (A i) (T i)) < 1/2 := by linarith
  apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_left h (by positivity : (0:ℝ)<P^2))
  unfold first
  rw [sum_comm,mul_sum,mul_sum]
  exact sum_le_sum fun i hi => loss_sum (ha i (mem_range.mp hi)) (hw i (mem_range.mp hi))

lemma second_bound {d : ℕ} (ha : ∀ i < d, ∀ x ∈ A i, x < P)
    (hw : ∀ i < d, 0 < wt (A i) (T i)) (hb : energy C A d ≤ 1/8) :
    ∑ s, second C A T d s ≤ (P:ℝ)^2 * (1/2) := by
  have h : 4*energy C A d ≤ 1/2 := by linarith
  apply le_trans _ (mul_le_mul_of_nonneg_left h (sq_nonneg _))
  unfold second energy
  rw [sum_comm,mul_sum,mul_sum]
  refine sum_le_sum fun j hj => ?_
  rw [sum_comm,mul_sum,mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hj' := mem_range.mp hj
  have hi' := (mem_range.mp hi).trans hj'
  exact (risk_sum C (ha i hi') (ha j hj') (hw i hi') (hw j hj')).le

theorem sparse_select {d : ℕ}
    (ha : ∀ i < d, ∀ x ∈ A i, x < P)
    (hw : ∀ i < d, 0 < wt (A i) (T i))
    (hb : ∑ i ∈ range d, (P:ℝ)/wt (A i) (T i) < 1/8)
    (he : energy C A d ≤ 1/8) :
    ∃ (s : ZMod P × ZMod P) (x : ℕ → ℕ),
      (∀ i < d, x i ∈ A i ∧ ev s (x i) ∈ T i) ∧
      ∀ i < d, ∀ j < d, i ≠ j → x i ≠ x j → ¬ C (x i) (x j) := by
  have h : ∃ s, first A T d s + second C A T d s < 1 := by
    by_contra! hn
    have hh := sum_le_sum (s:=univ) (fun s _ => hn s)
    rw [sum_const,nsmul_eq_mul,mul_one,card_univ,Fintype.card_prod,ZMod.card,sum_add_distrib] at hh
    push_cast at hh
    linarith [first_bound A T ha hw hb,second_bound C A T ha hw he]
  obtain ⟨s,hs⟩ := h
  have h1 : 0 ≤ first A T d s := sum_nonneg fun _ _ => loss_nonneg _ _ _
  have h2 : 0 ≤ second C A T d s :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => risk_nonneg C _ _ _ _ _
  have hl (i : ℕ) (hi : i < d) : loss (A i) (T i) s < 1 := by
    have hh : loss (A i) (T i) s ≤ first A T d s :=
      single_le_sum (f:=fun j => loss (A j) (T j) s)
        (fun _ _ => loss_nonneg _ _ _) (mem_range.mpr hi)
    linarith
  let L := fun i => hits (A i) (T i) s
  have hp (i : ℕ) (hi : i < d) : 0 < (L i).card := by
    have h' := (hw i hi).trans (many (hw i hi) (hl i hi))
    exact_mod_cast (pos_of_mul_pos_right h' (by positivity))
  have hgood : energy C L d < 1 := by
    apply lt_of_le_of_lt _ (show second C A T d s < 1 by linarith)
    refine sum_le_sum fun j hj => sum_le_sum fun i hi => ?_
    have hJ := mem_range.mp hj
    have hI := (mem_range.mp hi).trans hJ
    exact density_le C (hw i hI) (hw j hJ) (hl i hI) (hl j hJ)
  obtain ⟨x,hx,hh⟩ := resolve C L d hp hgood
  exact ⟨s,x,fun i hi => mem_filter.mp (hx i hi),hh⟩

#print axioms sparse_select
end
end GN53.General.Sparse
