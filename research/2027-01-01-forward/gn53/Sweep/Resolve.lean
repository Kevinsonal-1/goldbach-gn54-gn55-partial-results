import Independent
/- Selecting an independent transversal by fixing one coordinate at a time.
   Ambient pools may overlap. Conflicts on the diagonal are ignored here.
   In the final application, distinctness follows from the gap criterion. -/
namespace GN53.General.Sparse
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000

variable (C : ℕ → ℕ → Prop)
def edge (x y : ℕ) : ℝ := if x ≠ y ∧ (C x y ∨ C y x) then 1 else 0
def count (U V : Finset ℕ) : ℝ := ∑ x ∈ U, ∑ y ∈ V, edge C x y
def density (U V : Finset ℕ) : ℝ := count C U V / (U.card * (V.card:ℝ))
def energy (A : ℕ → Finset ℕ) (d : ℕ) : ℝ :=
  ∑ j ∈ range d, ∑ i ∈ range j, density C (A i) (A j)

lemma edge_nonneg (x y : ℕ) : 0 ≤ edge C x y := by unfold edge; split <;> norm_num
lemma count_nonneg (U V : Finset ℕ) : 0 ≤ count C U V :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => edge_nonneg C _ _
lemma density_nonneg (U V : Finset ℕ) : 0 ≤ density C U V :=
  div_nonneg (count_nonneg C _ _) (by positivity)

lemma average_left (U V : Finset ℕ) (hu : 0 < U.card) :
    ∑ x ∈ U, density C {x} V = U.card * density C U V := by
  have h : (U.card:ℝ) ≠ 0 := by positivity
  simp only [density,count,sum_singleton,card_singleton,Nat.cast_one,one_mul,← sum_div]
  rw [← div_div, mul_div_assoc',mul_div_cancel₀ _ h]

lemma density_symm (U V : Finset ℕ) : density C U V = density C V U := by
  unfold density count
  rw [sum_comm,mul_comm (U.card:ℝ)]
  refine congrArg (fun t : ℝ => t / _) (sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_)
  unfold edge
  split_ifs <;> first | rfl | tauto

lemma average_pair (A : ℕ → Finset ℕ) (i j t : ℕ) (hij : i < j)
    (ht : 0 < (A t).card) :
    ∑ x ∈ A t, density C (Function.update A t {x} i) (Function.update A t {x} j) =
      (A t).card * density C (A i) (A j) := by
  by_cases hi : i = t
  · subst t
    simp_rw [Function.update_self,Function.update_of_ne hij.ne']
    exact average_left C _ _ ht
  by_cases hj : j = t
  · subst t
    simp_rw [Function.update_self,Function.update_of_ne hij.ne]
    rw [density_symm C (A i) (A j)]
    simp_rw [density_symm C (A i) _]
    exact average_left C _ _ ht
  simp [Function.update_of_ne hi,Function.update_of_ne hj]

lemma improve (A : ℕ → Finset ℕ) {t : ℕ} (ht : 0 < (A t).card) (d : ℕ) :
    ∃ x ∈ A t, energy C (Function.update A t {x}) d ≤ energy C A d := by
  have he : ∑ x ∈ A t, energy C (Function.update A t {x}) d =
      (A t).card * energy C A d := by
    unfold energy
    rw [sum_comm,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm,mul_sum]
    exact sum_congr rfl fun i hi => average_pair C A i j t (mem_range.mp hi) ht
  by_contra! hn
  have hh := sum_lt_sum_of_nonempty (card_pos.mp ht) hn
  rw [he,sum_const,nsmul_eq_mul] at hh
  exact (lt_irrefl _ hh)

lemma resolve_aux (A : ℕ → Finset ℕ) (d : ℕ) (ha : ∀ i < d, 0 < (A i).card)
    (t : ℕ) (ht : t ≤ d) :
    ∃ V : ℕ → Finset ℕ, energy C V d ≤ energy C A d ∧
      (∀ i < t, ∃ x ∈ A i, V i = {x}) ∧ ∀ i ≥ t, V i = A i := by
  induction t with
  | zero => exact ⟨A,le_rfl,by simp,by simp⟩
  | succ t ih =>
    obtain ⟨V,he,hf,hg⟩ := ih (by omega)
    obtain ⟨x,hx,hx'⟩ := improve C V (t:=t) (by rw [hg t le_rfl]; exact ha t ht) d
    refine ⟨Function.update V t {x},hx'.trans he,?_,?_⟩
    · intro i hi
      by_cases hit : i = t
      · subst i
        rw [hg t le_rfl] at hx
        exact ⟨x,hx,Function.update_self _ _ _⟩
      rw [Function.update_of_ne hit]
      exact hf i (by omega)
    · intro i hi
      rw [Function.update_of_ne (show i ≠ t by omega)]
      exact hg i (by omega)

theorem resolve (A : ℕ → Finset ℕ) (d : ℕ) (ha : ∀ i < d, 0 < (A i).card)
    (h : energy C A d < 1) :
    ∃ x : ℕ → ℕ, (∀ i < d, x i ∈ A i) ∧ ∀ i < d, ∀ j < d, i ≠ j → x i ≠ x j → ¬ C (x i) (x j) := by
  obtain ⟨V,he,hf,_⟩ := resolve_aux C A d ha d le_rfl
  choose! x hx hv using hf
  have hs (i j : ℕ) (hij : i < j) (hj : j < d) : edge C (x i) (x j) < 1 := by
    have ht := single_le_sum (f:=fun k => ∑ l ∈ range k, density C (V l) (V k))
      (fun _ _ => sum_nonneg (fun _ _ => density_nonneg C _ _)) (mem_range.mpr hj)
    have hu := single_le_sum (f:=fun l => density C (V l) (V j))
      (fun _ _ => density_nonneg C _ _) (mem_range.mpr hij)
    have hw := (hu.trans ht).trans_lt (he.trans_lt h)
    simpa [hv i (by omega),hv j hj,density,count] using hw
  refine ⟨x,hx,?_⟩
  intro i hi j hj hn hd hc
  rcases hn.lt_or_gt with hij|hji
  · simpa [edge,hd,hc] using hs i j hij hj
  · simpa [edge,hd.symm,hc] using hs j i hji hi

#print axioms resolve
end
end GN53.General.Sparse
