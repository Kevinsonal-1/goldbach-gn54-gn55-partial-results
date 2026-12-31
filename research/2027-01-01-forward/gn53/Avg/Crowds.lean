import SparseDegree
namespace GN53.General.Sparse.Avg
open Finset
noncomputable section
set_option maxHeartbeats 1200000

def cap (B d i : ℕ) := 4*B*min (H i) d
def crowd (Q : Finset ℕ) (B d X a i : ℕ) := fibre Q X (cap B d i) a

lemma cappos {B d i : ℕ} (hb : 0 < B) (hi : i < d) : 0 < cap B d i :=
  Nat.mul_pos (by omega) (lt_min (Hpos i) (by omega))

lemma crowdpos {Q : Finset ℕ} {a : ℕ} (ha : a ∈ Q) (B d X i : ℕ) :
    0 < (crowd Q B d X a i).card :=
  card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩

lemma radius {X : ℕ} (hx : 0 < X) (B d : ℕ) :
    2 * (B * ∑ i ∈ range d, X / cap B d i) < X := by
  have h1 : 4*B*(∑ i ∈ range d, X/(4*B*H i)) < X := by
    rw [mul_sum]
    apply allocate hx
    intro i _
    rw [show 4*B*(X/(4*B*H i))*H i = X/(4*B*H i)*(4*B*H i) by ring]
    exact Nat.div_mul_le_self _ _
  have h2 : 4*B*(∑ _i ∈ range d, X/(4*B*d)) ≤ X := by
    rw [sum_const,card_range,smul_eq_mul,← mul_assoc]
    exact Nat.mul_div_le _ _
  have h3 : (∑ i ∈ range d, X/cap B d i) ≤
      (∑ i ∈ range d, X/(4*B*H i)) + ∑ _i ∈ range d, X/(4*B*d) := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    unfold cap
    rcases le_total (H i) d with h|h
    · rw [min_eq_left h]
      exact Nat.le_add_right _ _
    · rw [min_eq_right h]
      exact Nat.le_add_left _ _
  have h4 := Nat.mul_le_mul_left (4*B) h3
  rw [mul_add] at h4
  rw [← mul_assoc]
  nlinarith

lemma reciprocals {B d i X : ℕ} {Q : Finset ℕ} (hb : 0 < B) (hi : i < d)
    (hq : ∀ x ∈ Q, x ≤ 2*X) :
    ∑ a ∈ Q, (1:ℝ)/(crowd Q B d X a i).card ≤ cap B d i := by
  let m := cap B d i
  have hm : ∀ a ∈ Q, cell X m a ∈ range m :=
    fun a ha => mem_range.mpr (cell_bound (cappos hb hi) (hq a ha))
  rw [← sum_fiberwise_of_maps_to hm]
  refine (sum_le_sum (g:=fun _ => (1:ℝ)) ?_).trans (by simp [m])
  intro j _
  let U := Q.filter fun x => cell X m x = j
  have he : ∀ x ∈ U, (1:ℝ)/(crowd Q B d X x i).card = 1/(U.card:ℝ) := by
    intro x hx
    change (1:ℝ)/(fibre Q X m x).card = _
    unfold fibre
    rw [(mem_filter.mp hx).2]
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul]
  change (U.card:ℝ)*(1/(U.card:ℝ)) ≤ 1
  by_cases h : U.card = 0
  · simp [h]
  · have hp : (U.card:ℝ) ≠ 0 := by exact_mod_cast h
    field_simp
    exact le_rfl

#print axioms reciprocals
#print axioms radius
end
end GN53.General.Sparse.Avg
