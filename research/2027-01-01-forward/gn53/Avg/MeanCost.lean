import ShortTargets
import Crowds
namespace GN53.General.Sparse.Avg
open Finset
noncomputable section
set_option maxHeartbeats 1500000
variable {B d X D P W : ℕ} {Q : Finset ℕ} [Fact (Nat.Prime P)]

def fee (P B d X W : ℕ) (Q : Finset ℕ) (a : ℕ) : ℝ :=
  ∑ i ∈ range d, (P:ℝ)/wt (crowd Q B d X a i) (target P B W i)

lemma fee_total (hb : 0 < B) (hq : 0 < Q.card) (hQ : ∀ x ∈ Q, x ≤ 2*X)
    (hp : B * mass B W d < P) (hw : 64*B*P ≤ Q.card*W) :
    ∑ a ∈ Q, fee P B d X W Q a < (Q.card:ℝ)/16 := by
  have hP := (Fact.out : Nat.Prime P).pos
  have hW : 0 < W := Nat.pos_of_mul_pos_left ((by positivity : 0 < 64*B*P).trans_le hw)
  have hh := mul_lt_mul_of_pos_left (telescope d) (by positivity : 0 < (Q.card:ℝ)/16)
  rw [mul_one,mul_sum] at hh
  unfold fee
  rw [sum_comm]
  apply lt_of_le_of_lt _ hh
  refine sum_le_sum fun i hi => ?_
  have hI := mem_range.mp hi
  have hH := Hpos i
  have h' : cap B d i ≤ 4*B*H i := Nat.mul_le_mul_left _ (min_le_left _ _)
  have h1 := (reciprocals hb hI hQ).trans (show (cap B d i:ℝ) ≤ 4*B*(H i:ℝ) by exact_mod_cast h')
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (P:ℝ)/(W*(H i:ℝ)^2))
  calc
    _ = (P:ℝ)/(W*(H i:ℝ)^2) * ∑ a ∈ Q, (1:ℝ)/(crowd Q B d X a i).card := by
      rw [mul_sum]
      refine sum_congr rfl fun a ha => ?_
      unfold wt
      rw [(target_info hb hp hI).1]
      push_cast
      rw [div_mul_div_comm,mul_one,mul_comm ((W:ℝ)*(H i:ℝ)^2)]
    _ ≤ _ := h2
    _ ≤ _ := by
      have hr : (64:ℝ)*B*P ≤ (Q.card:ℝ)*W := by exact_mod_cast hw
      field_simp
      nlinarith

lemma energy_total (C : ℕ → ℕ → Prop)
    (hb : 0 < B) (hQ : ∀ x ∈ Q, x ≤ 2*X)
    (hD : ∀ x ∈ Q, (∑ y ∈ Q, edge C x y) ≤ D)
    (hm : 32*B*D*d^3 ≤ Q.card) :
    ∑ a ∈ Q, energy C (crowd Q B d X a) d ≤ (Q.card:ℝ)/16 := by
  let c := (D:ℝ)*(4*B*(d:ℝ))
  have hc : 0 ≤ c := by unfold c; positivity
  have he : ∑ a ∈ Q, energy C (crowd Q B d X a) d ≤ ∑ j ∈ range d, ∑ _i ∈ range j, c := by
    unfold energy
    rw [sum_comm]
    refine sum_le_sum fun j hj => ?_
    rw [sum_comm]
    refine sum_le_sum fun i _ => ?_
    have hx := reciprocals hb (mem_range.mp hj) hQ
    have h' : cap B d j ≤ 4*B*d := Nat.mul_le_mul_left _ (min_le_right _ _)
    have hz := hx.trans (show (cap B d j:ℝ) ≤ 4*B*(d:ℝ) by exact_mod_cast h')
    have hr := mul_le_mul_of_nonneg_left hz (show (0:ℝ) ≤ D by positivity)
    rw [mul_sum] at hr
    refine le_trans (sum_le_sum ?_) hr
    intro a ha
    rw [← mul_div_assoc,mul_one]
    exact degree_density C hD (filter_subset _ _) (filter_subset _ _)
      (crowdpos ha B d X i) (crowdpos ha B d X j)
  have ht : (32:ℝ)*B*D*d^3 ≤ Q.card := by exact_mod_cast hm
  have hu : (d:ℝ)^2*c ≤ (Q.card:ℝ)/8 := by unfold c; linarith
  linarith [triangle d c hc]

lemma pick (C : ℕ → ℕ → Prop)
    (hb : 0 < B) (hq : 0 < Q.card) (hQ : ∀ x ∈ Q, x ≤ 2*X)
    (hp : B * mass B W d < P) (hw : 64*B*P ≤ Q.card*W)
    (hD : ∀ x ∈ Q, (∑ y ∈ Q, edge C x y) ≤ D)
    (hm : 32*B*D*d^3 ≤ Q.card) :
    ∃ a ∈ Q, fee P B d X W Q a < 1/8 ∧ energy C (crowd Q B d X a) d ≤ 1/8 := by
  have hs := add_lt_add_of_lt_of_le (fee_total hb hq hQ hp hw) (energy_total C hb hQ hD hm)
  rw [← sum_add_distrib] at hs
  have ht : ∃ a ∈ Q, fee P B d X W Q a + energy C (crowd Q B d X a) d < 1/8 := by
    by_contra! hn
    have h := sum_le_sum hn
    rw [sum_const,nsmul_eq_mul] at h
    linarith
  obtain ⟨a,ha,h⟩ := ht
  have h1 : 0 ≤ fee P B d X W Q a := sum_nonneg fun _ _ => by unfold wt; positivity
  have h2 : 0 ≤ energy C (crowd Q B d X a) d :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => density_nonneg C _ _
  exact ⟨a,ha,by linarith,by linarith⟩

#print axioms pick
end
end GN53.General.Sparse.Avg
