import Mathlib
namespace CurvatureMix
open Finset
open scoped Classical
noncomputable section

variable {α : Type*} [Fintype α]
def size (α : Type*) [Fintype α] : ℚ := Fintype.card α

variable (ban : α → α → α → Prop)
def single := ∀ x y z w, ban x y z → ban x y w → z = w
def ways : ℕ → α → α → ℚ
  | 0, _, _ => 1
  | i+1, x, y => ∑ z : α, if ban x y z then 0 else ways i y z

theorem drop (h : single ban) (x y : α) (f : α → ℚ) {M : ℚ} (hM : 0 ≤ M)
    (hf : ∀ z, 0 ≤ f z ∧ f z ≤ M) :
    (∑ z, f z) - M ≤ ∑ z, (if ban x y z then 0 else f z : ℚ) ∧
    (∑ z, (if ban x y z then 0 else f z : ℚ)) ≤ ∑ z, f z := by
  constructor
  · by_cases ex : ∃ z, ban x y z
    · obtain ⟨w,hw⟩ := ex
      have e : (∑ z : α, f z) =
          (∑ z, (if ban x y z then 0 else f z : ℚ)) + f w := by
        rw [← show (∑ z : α, if z=w then f z else 0) = f w by simp,← sum_add_distrib]
        apply sum_congr rfl
        intro z _
        by_cases bz : ban x y z
        · simp [h x y z w bz hw,hw]
        · have hne : z ≠ w := fun he => bz (he.symm ▸ hw)
          simp [bz,hne]
      linarith [(hf w).2]
    · push Not at ex
      simp [ex,hM]
  · apply sum_le_sum
    intro z _
    split
    · exact (hf z).1
    · exact le_rfl

theorem pos (i : ℕ) (x y : α) : 0 ≤ ways ban i x y := by
  induction i generalizing x y with
  | zero => simp [ways]
  | succ i ih =>
    rw [ways]
    exact sum_nonneg fun z _ => by split <;> first | exact le_rfl | exact ih _ _

def mass (i : ℕ) := ∑ z : α, ∑ w : α, ways ban i z w

theorem two (h : single ban) (i : ℕ) (x y : α) {M : ℚ} (hm : 0 ≤ M)
    (hu : ∀ z w, ways ban i z w ≤ M) :
    mass ban i - 2*size α*M ≤ ways ban (i+2) x y ∧
    ways ban (i+2) x y ≤ mass ban i := by
  have hs : 0 ≤ size α := by unfold size; positivity
  have inner (z : α) :
      (∑ w, ways ban i z w)-M ≤ ways ban (i+1) y z ∧
      ways ban (i+1) y z ≤ ∑ w, ways ban i z w := by
    rw [ways]
    exact drop ban h y z _ hm fun w => ⟨pos ban _ _ _,hu _ _⟩
  have aux (z : α) : ways ban (i+1) y z ≤ size α*M := by
    apply (inner z).2.trans
    simpa [size] using sum_le_sum (s := (univ : Finset α)) (fun w _ => hu z w)
  have d := drop ban h x y (ways ban (i+1) y) (mul_nonneg hs hm)
    (fun z => ⟨pos ban _ _ _,aux z⟩)
  rw [ways]
  refine ⟨le_trans ?_ d.1,d.2.trans (sum_le_sum fun z _ => (inner z).2)⟩
  have e := sum_le_sum (s := (univ : Finset α)) fun z _ => (inner z).1
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul] at e
  unfold mass size
  unfold size at *
  linarith

theorem regular [Nonempty α] (h : single ban) (hg : 9 ≤ size α)
    (i : ℕ) (x y z w : α) :
    ways ban i x y ≤ 2*ways ban i z w ∧
    size α * (ways ban i x y - ways ban i z w) ≤ 8*ways ban i z w := by
  induction i using Nat.twoStepInduction generalizing x y z w with
  | zero => simp [ways]
  | one =>
    have b (s t : α) : size α - 1 ≤ ways ban 1 s t ∧ ways ban 1 s t ≤ size α := by
      simpa [ways,size] using drop ban h s t (fun _ => 1) (M := 1)
        (by norm_num) (fun _ => by norm_num)
    have h1 := (b x y).2
    have h2 := (b z w).1
    constructor
    · linarith
    · have := mul_le_mul_of_nonneg_left (show ways ban 1 x y - ways ban 1 z w ≤ 1 by linarith)
        (show 0 ≤ size α by linarith)
      linarith
  | more i hi _ =>
    obtain ⟨⟨s,t⟩,_,hx⟩ := exists_max_image (univ : Finset (α × α))
      (fun p => ways ban i p.1 p.2) univ_nonempty
    let M := ways ban i s t
    have hm : 0 ≤ M := pos ban _ _ _
    have hu (p q : α) : ways ban i p q ≤ M := hx (p,q) (mem_univ _)
    have lower : size α * (size α*M) ≤ 2 * mass ban i := by
      have e := sum_le_sum (s := (univ : Finset α)) fun p _ =>
        sum_le_sum (s := (univ : Finset α)) fun q _ => (hi s t p q).1
      simpa only [mass,M,sum_const,card_univ,nsmul_eq_mul,← mul_sum,size] using e
    have h1 := (two ban h i x y hm hu).2
    have h2 := (two ban h i z w hm hu).1
    have hs : 0 ≤ size α := by linarith
    have pM := mul_nonneg hs hm
    have e := mul_le_mul_of_nonneg_right hg pM
    constructor
    · linarith
    · have := mul_le_mul_of_nonneg_left
        (show ways ban (i+2) x y - ways ban (i+2) z w ≤ 2*size α*M by linarith) hs
      linarith

theorem dist [Nonempty α] (h : single ban) (hg : 9 ≤ size α)
    (i : ℕ) (x y z w : α) :
    |size α * (ways ban i x y - ways ban i z w)| ≤ 8 * ways ban i z w := by
  apply abs_le.mpr
  refine ⟨?_,(regular ban h hg i x y z w).2⟩
  by_cases e : ways ban i x y ≤ ways ban i z w
  · linarith [(regular ban h hg i z w x y).2]
  · have e1 := mul_nonneg (show 0 ≤ size α by linarith)
      (sub_nonneg.mpr (le_of_not_ge e))
    linarith [pos ban i z w]

theorem pair_bound {β : Type*} [Fintype β] (u v : β → ℚ) (g : ℚ)
    (hu : ∀ x y, |g*(u x-u y)| ≤ 8*u y)
    (hv : ∀ x y, |g*(v x-v y)| ≤ 8*v y) :
    g^2 * |size β * (∑ x, u x*v x) - (∑ x, u x)*(∑ x, v x)| ≤
      32 * (∑ x, u x)*(∑ x, v x) := by
  let C := fun x y => (g*(u x-u y))*(g*(v x-v y))
  have e (x y : β) : |C x y| ≤ 64*u y*v x := by
    have a := hu x y
    have b := hv y x
    rw [← neg_sub (v x) (v y),mul_neg,abs_neg] at b
    unfold C
    rw [abs_mul]
    convert mul_le_mul a b (abs_nonneg _) ((abs_nonneg _).trans a) using 1
    ring
  have t : |∑ x, ∑ y, C x y| ≤ ∑ x, ∑ y, 64*u y*v x :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ =>
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => e x y))
  have id : (∑ x, ∑ y, C x y) =
      2*g^2*(size β * (∑ x, u x*v x) - (∑ x, u x)*(∑ x, v x)) := by
    have ex (x y : β) : C x y =
        g^2*((u x*v x+u y*v y)-(u x*v y+v x*u y)) := by unfold C; ring
    have d1 (x : β) :
        (∑ y, C x y) = g^2*((size β * (u x*v x) + ∑ y,u y*v y) -
          (u x*(∑ y,v y) + v x*(∑ y,u y))) := by
      simp only [ex,← mul_sum,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,
        nsmul_eq_mul,size]
      ring
    simp only [d1,← mul_sum,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,
        nsmul_eq_mul,← sum_mul,size]
    ring
  have id2 : (∑ x, ∑ y, 64*u y*v x) = 64*(∑ x,u x)*(∑ x,v x) := by
    simp only [← sum_mul,← mul_sum]
  rw [id,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*g^2),id2] at t
  linarith

def L (i : ℕ) (v : α × α) := ways ban i v.2 v.1
def R (i : ℕ) (v : α × α) := ways ban i v.1 v.2
theorem uniform [Nonempty α] (h : single ban) (hg : 9 ≤ size α) (a b : ℕ) :
    (size α)^2 * |size (α × α) * (∑ v, L ban a v * R ban b v) -
        (∑ v, L ban a v)*(∑ v, R ban b v)| ≤
      32 * (∑ v, L ban a v)*(∑ v, R ban b v) :=
  pair_bound _ _ _ (fun _ _ => dist ban h hg a _ _ _ _)
    (fun _ _ => dist ban h hg b _ _ _ _)

theorem residue {p : ℕ} [Fact p.Prime] (n : ZMod p) :
    single (fun x y z : {x : ZMod p // x ≠ 0 ∧ x ≠ n} =>
      x.val + z.val = 2*y.val) := by
  intro x y z w hz hw
  exact Subtype.ext (add_left_cancel (hz.trans hw.symm))

#print axioms uniform
#print axioms residue
end
end CurvatureMix

