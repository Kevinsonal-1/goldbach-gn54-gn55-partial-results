import Mathlib

/- Pairwise independent evaluation of a uniform affine map on a prime field.
   The sets to be hit can differ at every index. No condition on the digit base. -/
namespace GN53.General
open Finset
noncomputable section
set_option maxHeartbeats 1200000
variable {P : ℕ} [Fact (Nat.Prime P)]

def ev (s : ZMod P × ZMod P) (x : ℕ) := s.1 * x + s.2

def two {x y : ℕ} (h : (x : ZMod P) ≠ y) :
    ZMod P × ZMod P ≃ ZMod P × ZMod P where
  toFun s := (ev s x, ev s y)
  invFun z := ((z.1-z.2)/(x-y), z.1-((z.1-z.2)/(x-y))*(x : ZMod P))
  left_inv := by
    rintro ⟨a,b⟩
    have he : (a*x+b-(a*y+b)) / ((x:ZMod P)-y) = a := by
      apply (div_eq_iff (sub_ne_zero.mpr h)).mpr
      ring
    simp only [ev,he]
    simp
  right_inv := by
    rintro ⟨a,b⟩
    apply Prod.ext
    · simp [ev]
    · change (a-b)/((x:ZMod P)-y)*y + (a-(a-b)/((x:ZMod P)-y)*x) = b
      have he := div_mul_cancel₀ (a-b) (sub_ne_zero.mpr h)
      linear_combination -he

def score (T : Finset (ZMod P)) (x : ZMod P) : ℝ :=
  (if x ∈ T then P else 0) - (T.card:ℝ)

lemma mean (T : Finset (ZMod P)) : ∑ x, score T x = 0 := by
  simp [score,sum_sub_distrib,ZMod.card]
  ring

lemma square (T : Finset (ZMod P)) :
    ∑ x, (score T x)^2 ≤ (P:ℝ)^2 * T.card := by
  have h (x : ZMod P) : (score T x)^2 =
      (if x ∈ T then (P:ℝ)^2 - 2*P*T.card else 0) + (T.card:ℝ)^2 := by
    unfold score
    split <;> ring
  simp_rw [h]
  simp [sum_add_distrib,ZMod.card]
  nlinarith [show 0 ≤ (P:ℝ) * T.card^2 by positivity]

lemma cross (T : Finset (ZMod P)) {x y : ℕ} (h : (x:ZMod P) ≠ y) :
    ∑ s, score T (ev s x) * score T (ev s y) = 0 := by
  rw [Fintype.sum_equiv (two h) (fun s => score T (ev s x) * score T (ev s y)) (fun z => score T z.1 * score T z.2) (fun _ => rfl)]
  simp [Fintype.sum_prod_type,← mul_sum,mean]

lemma diagonal (T : Finset (ZMod P)) (x : ℕ) :
    ∑ s, score T (ev s x) * score T (ev s x) ≤ (P:ℝ)^3 * T.card := by
  let y := x+1
  have hn : (x:ZMod P) ≠ y := by simp [y]
  rw [Fintype.sum_equiv (two hn) (fun s => score T (ev s x) * score T (ev s x)) (fun z => score T z.1 * score T z.1) (fun _ => rfl)]
  simp only [Fintype.sum_prod_type,sum_const,card_univ,ZMod.card,nsmul_eq_mul,← sq,← mul_sum]
  exact (mul_le_mul_of_nonneg_left (square T) (Nat.cast_nonneg P)).trans_eq (by ring)

def misses (A : Finset ℕ) (T : Finset (ZMod P)) :=
  univ.filter fun s => ∀ x ∈ A, ev s x ∉ T

lemma variance (A : Finset ℕ) (T : Finset (ZMod P)) (ha : ∀ x ∈ A, x < P) :
    (misses A T).card * ((A.card:ℝ) * T.card)^2 ≤
      A.card * ((P:ℝ)^3 * T.card) := by
  let f := fun s x => score T (ev s x)
  have hsmall : (misses A T).card * ((A.card:ℝ) * T.card)^2 ≤
      ∑ s, (∑ x ∈ A, f s x)^2 := by
    rw [← nsmul_eq_mul,← sum_const]
    refine (sum_le_sum (g:=fun s => (∑ x ∈ A, f s x)^2) ?_).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _))
    intro s hs
    have hv : ∀ x ∈ A, f s x = -(T.card:ℝ) := by
      intro x hx
      simp [f,score,(mem_filter.mp hs).2 x hx]
    rw [sum_congr rfl hv]
    simp
  apply hsmall.trans
  simp_rw [sq, sum_mul, mul_sum]
  rw [sum_comm,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun x hx => ?_
  rw [sum_comm,sum_eq_single_of_mem x hx]
  · exact diagonal T x
  · intro y hy hne
    apply cross
    intro he
    apply hne.symm
    simpa [ZMod.val_natCast_of_lt (ha x hx),ZMod.val_natCast_of_lt (ha y hy)] using
      congrArg ZMod.val he

theorem simultaneous {d : ℕ} (A : ℕ → Finset ℕ) (T : ℕ → Finset (ZMod P))
    (ha : ∀ i < d, ∀ x ∈ A i, x < P)
    (hpos : ∀ i < d, 0 < (A i).card * (T i).card)
    (hcost : ∑ i ∈ range d, (P:ℝ) / ((A i).card * ((T i).card:ℝ)) < 1) :
    ∃ s : ZMod P × ZMod P, ∀ i < d, ∃ x ∈ A i, ev s x ∈ T i := by
  let B := fun i => misses (A i) (T i)
  have hP : (0:ℝ) < P := by exact_mod_cast (Fact.out : Nat.Prime P).pos
  have hb : ((range d).biUnion B).card < (univ : Finset (ZMod P × ZMod P)).card := by
    apply lt_of_le_of_lt card_biUnion_le
    simp only [card_univ,Fintype.card_prod,ZMod.card]
    suffices (∑ i ∈ range d, ((B i).card:ℝ)) < (P:ℝ)*P by exact_mod_cast this
    have hu := mul_lt_mul_of_pos_left hcost (show (0:ℝ)< P*P by positivity)
    rw [mul_one,mul_sum] at hu
    refine lt_of_le_of_lt (sum_le_sum ?_) hu
    intro i hi
    have h := mem_range.mp hi
    have hh : (0:ℝ) < (A i).card * ((T i).card:ℝ) := by exact_mod_cast hpos i h
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hh).mpr
    apply le_of_mul_le_mul_right _ hh
    convert variance (A i) (T i) (ha i h) using 1 <;> (try unfold B) <;> ring
  obtain ⟨s,_,hs⟩ := exists_mem_notMem_of_card_lt_card hb
  refine ⟨s,fun i hi => ?_⟩
  by_contra! hn
  exact hs (mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem_filter.mpr ⟨mem_univ _,hn⟩⟩)

#print axioms simultaneous
end
end GN53.General
