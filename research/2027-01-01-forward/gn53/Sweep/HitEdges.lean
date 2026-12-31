import Resolve
import SparseMoment
namespace GN53.General.Sparse
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
variable {P : ℕ} [Fact (Nat.Prime P)]
variable (C : ℕ → ℕ → Prop)

lemma one_pair (T W : Finset (ZMod P)) {x y : ℕ} (hx : x < P) (hy : y < P) :
    (∑ s, if ev s x ∈ T then (if ev s y ∈ W then edge C x y else 0) else 0)
    = T.card * ((W.card:ℝ) * edge C x y) := by
  by_cases hxy : x = y
  · subst y
    simp [edge]
  have h : (x:ZMod P) ≠ y := by
    intro he
    apply hxy
    simpa [ZMod.val_natCast_of_lt hx,ZMod.val_natCast_of_lt hy] using congrArg ZMod.val he
  rw [Fintype.sum_equiv (two h)
    (fun s => if ev s x ∈ T then (if ev s y ∈ W then edge C x y else 0) else 0)
    (fun z => if z.1 ∈ T then (if z.2 ∈ W then edge C x y else 0) else 0) (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  have h1 (u : ZMod P) : (∑ v : ZMod P, if u ∈ T then
      (if v ∈ W then edge C x y else 0) else 0) =
      if u ∈ T then (W.card:ℝ)*edge C x y else 0 := by
    by_cases h' : u ∈ T <;> simp [h']
  simp_rw [h1]
  simp

lemma pairs_sum (T W : Finset (ZMod P)) {U V : Finset ℕ}
    (hu : ∀ x ∈ U, x < P) (hv : ∀ y ∈ V, y < P) :
    ∑ s, count C (hits U T s) (hits V W s) = T.card * ((W.card:ℝ) * count C U V) := by
  unfold count hits
  have hid (s : ZMod P × ZMod P) (x : ℕ) : (if ev s x ∈ T then
      (∑ y ∈ V, if ev s y ∈ W then edge C x y else 0) else 0) =
      ∑ y ∈ V, if ev s x ∈ T then (if ev s y ∈ W then edge C x y else 0) else 0 := by
    by_cases hh : ev s x ∈ T <;> simp [hh]
  simp_rw [sum_filter,hid]
  rw [sum_comm,mul_sum,mul_sum]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_comm,mul_sum,mul_sum]
  exact sum_congr rfl fun y hy => one_pair C T W (hu _ hx) (hv _ hy)

def risk (U V : Finset ℕ) (T W : Finset (ZMod P)) (s : ZMod P × ZMod P) : ℝ :=
  4 * (P:ℝ)^2 * count C (hits U T s) (hits V W s) / (wt U T * wt V W)

lemma risk_nonneg (U V : Finset ℕ) (T W : Finset (ZMod P)) (s : ZMod P × ZMod P) :
    0 ≤ risk C U V T W s := by
  have := count_nonneg C (hits U T s) (hits V W s)
  unfold risk wt
  positivity

lemma risk_sum {U V : Finset ℕ} {T W : Finset (ZMod P)}
    (hu : ∀ x ∈ U, x < P) (hv : ∀ y ∈ V, y < P)
    (ht : 0 < wt U T) (hw : 0 < wt V W) :
    ∑ s, risk C U V T W s = (P:ℝ)^2 * (4 * density C U V) := by
  unfold risk density
  rw [← sum_div,← mul_sum,pairs_sum C T W hu hv]
  unfold wt at *
  have h1 : (0:ℝ) < U.card := pos_of_mul_pos_left ht (by positivity)
  have h2 : (0:ℝ) < V.card := pos_of_mul_pos_left hw (by positivity)
  have h3 : (0:ℝ) < T.card := pos_of_mul_pos_right ht (by positivity)
  have h4 : (0:ℝ) < W.card := pos_of_mul_pos_right hw (by positivity)
  field_simp

lemma density_le {U V : Finset ℕ} {T W : Finset (ZMod P)} {s : ZMod P × ZMod P}
    (ht : 0 < wt U T) (hw : 0 < wt V W)
    (hu : loss U T s < 1) (hv : loss V W s < 1) :
    density C (hits U T s) (hits V W s) ≤ risk C U V T W s := by
  have hi := many ht hu
  have hj := many hw hv
  have h1 : (0:ℝ) < (hits U T s).card := pos_of_mul_pos_right (ht.trans hi) (by positivity)
  have h2 : (0:ℝ) < (hits V W s).card := pos_of_mul_pos_right (hw.trans hj) (by positivity)
  unfold density risk
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h := mul_le_mul hi.le hj.le hw.le (ht.trans hi).le
  exact (mul_le_mul_of_nonneg_left h (count_nonneg C _ _)).trans_eq (by ring)

#print axioms risk_sum
#print axioms density_le
end
end GN53.General.Sparse
