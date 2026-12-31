import Mathlib
open Finset
noncomputable section
namespace GN53.ChenSmooth

def cube (s : Finset ℕ) (t : ℕ → ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  ∑ b ∈ s.powerset, (-1:ℝ)^b.card * f (x + ∑ p ∈ b, t p)

lemma pivot {s : Finset ℕ} {p : ℕ} (hp : p ∉ s) (t : ℕ → ℝ) (f : ℝ → ℝ) (x : ℝ) :
    cube (insert p s) t f x = cube s t f x - cube s t f (x + t p) := by
  unfold cube
  rw [sum_powerset_insert hp,sub_eq_add_neg,←sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro b hb
  have h : p ∉ b := fun h => hp (mem_powerset.mp hb h)
  rw [card_insert_of_notMem h,sum_insert h,pow_succ,←add_assoc]
  ring

lemma cube_deriv (s : Finset ℕ) (t : ℕ → ℝ) {f g : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (g x) x) (x : ℝ) :
    HasDerivAt (cube s t f) (cube s t g x) x := by
  induction s using Finset.induction_on generalizing x with
  | empty =>
    rw [show cube ∅ t f = f by ext y; simp [cube]]
    simpa [cube] using hf x
  | @insert p s hp ih =>
    rw [show cube (insert p s) t f = _ from funext (pivot hp t f),pivot hp]
    have h : HasDerivAt (fun y => cube s t f (y + t p)) (cube s t g (x + t p)) x := by
      simpa [Function.comp_def] using (ih (x + t p)).comp x ((hasDerivAt_id' x).add_const (t p))
    exact (ih x).sub h

theorem saving (s : Finset ℕ) (t : ℕ → ℝ) (F : ℕ → ℝ → ℝ) (B : ℝ)
    (ht : ∀ p ∈ s, 0 < t p)
    (hf : ∀ i < s.card, ∀ x, HasDerivAt (F i) (F (i+1) x) x)
    (hb : ∀ x, |F s.card x| ≤ B) (x : ℝ) :
    |cube s t (F 0) x| ≤ B * ∏ p ∈ s, t p := by
  induction s using Finset.induction_on generalizing F x with
  | empty => simpa [cube] using hb x
  | @insert p s hp ih =>
    rw [card_insert_of_notMem hp] at hf hb
    have hd := cube_deriv s t (hf 0 (Nat.succ_pos _))
    have hh := ht p (mem_insert_self _ _)
    have hl : x < x + t p := by linarith
    obtain ⟨c,_,hc⟩ := exists_hasDerivAt_eq_slope _ _ hl
      (fun y _ => (hd y).continuousAt.continuousWithinAt) (fun y _ => hd y)
    rw [add_sub_cancel_left,eq_div_iff hh.ne'] at hc
    have h := ih (fun i => F (i+1)) (fun q hq => ht q (mem_insert_of_mem hq))
      (fun i hi => hf (i+1) (Nat.succ_lt_succ hi)) hb c
    rw [pivot hp,abs_sub_comm,←hc,abs_mul,abs_of_pos hh,prod_insert hp,mul_comm (t p),←mul_assoc]
    exact mul_le_mul_of_nonneg_right h hh.le

theorem mixed (s r : Finset ℕ) (t : ℕ → ℝ) (F : ℕ → ℝ → ℝ) (B : ℝ)
    (hs : Disjoint s r) (ht : ∀ p ∈ s, 0 < t p)
    (hf : ∀ i < s.card, ∀ x, HasDerivAt (F i) (F (i+1) x) x)
    (hb : ∀ x, |F s.card x| ≤ B) (x : ℝ) :
    |cube (s ∪ r) t (F 0) x| ≤ (2:ℝ)^r.card * (B * ∏ p ∈ s, t p) := by
  induction r using Finset.induction_on generalizing x with
  | empty => simpa using saving s t F B ht hf hb x
  | @insert p r hp ih =>
    have hnp : p ∉ s := fun h => disjoint_left.mp hs h (mem_insert_self p _)
    have hsr : Disjoint s r := disjoint_left.mpr fun q hq hr =>
      disjoint_left.mp hs hq (mem_insert_of_mem hr)
    rw [union_insert, pivot (by simp [hp,hnp]),card_insert_of_notMem hp,pow_succ]
    exact (abs_sub _ _).trans ((add_le_add (ih hsr x) (ih hsr (x+t p))).trans (by ring_nf; exact le_rfl))

#print axioms mixed
#print axioms pivot
#print axioms cube_deriv
#print axioms saving
end GN53.ChenSmooth
