import SparseGap
namespace GN53.General.Sparse
open Finset
noncomputable section
set_option maxHeartbeats 1400000
variable (C : ℕ → ℕ → Prop)

lemma triangle (d : ℕ) (c : ℝ) (hc : 0 ≤ c) :
    2 * (∑ j ∈ range d, ∑ _i ∈ range j, c) ≤ (d:ℝ)^2 * c := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ,sum_const,card_range,nsmul_eq_mul]
    push_cast
    linarith

lemma degree_density {Q U V : Finset ℕ} {D : ℕ}
    (hD : ∀ x ∈ Q, (∑ y ∈ Q, edge C x y) ≤ D)
    (hu : U ⊆ Q) (hv : V ⊆ Q) (hp : 0 < U.card) (hq : 0 < V.card) :
    density C U V ≤ (D:ℝ)/V.card := by
  have h : count C U V ≤ U.card * (D:ℝ) := by
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun x hx => ?_
    exact (sum_le_sum_of_subset_of_nonneg hv (fun _ _ _ => edge_nonneg C _ _)).trans (hD x (hu hx))
  unfold density
  apply (div_le_iff₀ (by positivity : 0 < (U.card:ℝ)*V.card)).mpr
  refine h.trans_eq ?_
  field_simp

lemma degree_energy {B d X D a : ℕ} {Q : Finset ℕ}
    (hq : 0 < Q.card)
    (hD : ∀ x ∈ Q, (∑ y ∈ Q, edge C x y) ≤ D)
    (hm : 8*B*D*d^4*(d+1)^2 ≤ Q.card)
    (hf : ∀ i < d, Q.card < (fibre Q X (cells B i) a).card * (2*B*H i^2)) :
    energy C (fun i => fibre Q X (cells B i) a) d ≤ 1/8 := by
  let V := fun i => fibre Q X (cells B i) a
  have hsub (i : ℕ) : V i ⊆ Q := filter_subset _ _
  have hp (i : ℕ) (hi : i < d) : 0 < (V i).card :=
    Nat.pos_of_mul_pos_right (hq.trans (hf i hi))
  let R : ℕ := 2*B*(d*(d+1))^2
  let c := (D:ℝ)*R/Q.card
  have hc : 0 ≤ c := by unfold c; positivity
  have hd (i j : ℕ) (hi : i < j) (hj : j < d) : density C (V i) (V j) ≤ c := by
    refine (degree_density C hD (hsub i) (hsub j) (hp i (hi.trans hj)) (hp j hj)).trans ?_
    have h := hp j hj
    have hl : Q.card ≤ (V j).card * R := by
      refine (hf j hj).le.trans ?_
      unfold R H
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (Nat.mul_le_mul (show j+1 ≤ d by omega) (show j+2 ≤ d+1 by omega)) _))
    unfold c
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have ht : (Q.card:ℝ) ≤ R*((V j).card:ℝ) := by rw [mul_comm]; exact_mod_cast hl
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ht (by positivity)
  have he : energy C V d ≤ ∑ j ∈ range d, ∑ _i ∈ range j, c :=
    sum_le_sum fun j hj => sum_le_sum fun i hi => hd i j (mem_range.mp hi) (mem_range.mp hj)
  have hu : (d:ℝ)^2*c ≤ 1/4 := by
    unfold c
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    have h0 : 4*d^2*(D*R) ≤ Q.card := by
      convert hm using 1
      unfold R
      ring
    have hh : (4:ℝ)*d^2*(D*(R:ℝ)) ≤ Q.card := by exact_mod_cast h0
    linarith
  change energy C V d ≤ 1/8
  linarith [triangle d c hc]

theorem sparse_degree {B d k X D : ℕ} {Q : Finset ℕ}
    (hB : 0 < B) (hk : 0 < k) (hx : 2*k ≤ X)
    (hQ : ∀ x ∈ Q, X ≤ x ∧ x ≤ 2*X)
    (hmod : ∀ x ∈ Q, ∀ a ∈ Q, x%k = a%k)
    (hn : demand B d < Q.card)
    (hD : ∀ x ∈ Q, (∑ y ∈ Q, edge C x y) ≤ D)
    (hm : 8*B*D*d^4*(d+1)^2 ≤ Q.card) :
    Free C Q B d k X := by
  apply sparse C hB hk hx hQ hmod hn
  exact fun _ _ hf => degree_energy C (by omega) hD hm hf

#print axioms degree_energy
#print axioms sparse_degree
end
end GN53.General.Sparse
