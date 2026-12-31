import Pools
namespace GN53.General
open Finset
noncomputable section
set_option maxHeartbeats 1600000

def Wide (B d k X : ℕ) (x : ℕ → ℕ) : Prop :=
  ∀ c : ℕ → ℤ, (∀ i < d, |c i| ≤ (B:ℤ)) → (∃ i < d, c i ≠ 0) →
    ∀ r : ℕ, B*(d*(2*X))+k ≤ r → ∀ z : ℤ,
      (k:ℤ) ≤ |∑ i ∈ range d, c i * x i + z * r|

def need (B d : ℕ) := 52352 * B^2 * (B+1)^d

theorem pooled {B d k X : ℕ} {Q : Finset ℕ}
    (hB : 0 < B) (hk : 0 < k) (hx : 2*k ≤ X)
    (hQ : ∀ x ∈ Q, X ≤ x ∧ x ≤ 2*X)
    (hmod : ∀ x ∈ Q, ∀ a ∈ Q, x%k = a%k)
    (hn : need B d < Q.card) :
    ∃ x : ℕ → ℕ, (∀ i < d, x i ∈ Q) ∧ Wide B d k X x := by
  have hq : 0 < Q.card := by omega
  obtain ⟨a,ha,hrad,hf⟩ := anchor hB (by omega) hq hQ d
  let A := fun i => fibre Q X (cells B i) a
  have hs (i : ℕ) (x : ℕ) (hx : x ∈ A i) : x ∈ Q := (mem_filter.mp hx).1
  obtain ⟨P,hbig,hprime⟩ := Nat.exists_infinite_primes (2*X+Q.card+1)
  let _ : Fact (Nat.Prime P) := ⟨hprime⟩
  let W := 2*B*(P/Q.card+1)
  have hw : W * Q.card ≤ 4*B*P := by
    have hh : (P/Q.card+1)*Q.card ≤ 2*P := by
      rw [add_mul,one_mul]
      have := Nat.div_mul_le_self P Q.card
      omega
    unfold W
    rw [mul_assoc (2*B)]
    exact (Nat.mul_le_mul_left (2*B) hh).trans_eq (by ring)
  have hp : B * mass B W d < P := by
    have hm := (Nat.le_add_right _ _).trans (total hB W d)
    apply (Nat.mul_lt_mul_right hq).mp
    calc
      _ ≤ B * (13088*W*(B+1)^d) * Q.card := by gcongr
      _ = B * 13088 * (B+1)^d * (W * Q.card) := by ring
      _ ≤ B * 13088 * (B+1)^d * (4*B*P) := by gcongr
      _ = P * need B d := by unfold need; ring
      _ < _ := Nat.mul_lt_mul_of_pos_left hn hprime.pos
  let T := target P B W
  have hl (i : ℕ) (hi : i < d) : P * H i ≤ (A i).card * (T i).card := by
    have hi' : P < Q.card*(P/Q.card+1) := Nat.lt_mul_div_succ P hq
    have hfi : Q.card < (A i).card * (2*B*H i^2) := hf i hi
    unfold T
    rw [(target_info hB hp hi).1]
    calc
      _ ≤ ((A i).card * (2*B*H i^2)) * (P/Q.card+1) * H i :=
        Nat.mul_le_mul_right _ (hi'.le.trans (Nat.mul_le_mul_right _ hfi.le))
      _ = _ := by unfold W; ring
  have hw' (i : ℕ) (hi : i < d) : 0 < (A i).card * (T i).card :=
    (Nat.mul_pos hprime.pos (Hpos i)).trans_le (hl i hi)
  have hc : ∑ i ∈ range d, (P:ℝ) / ((A i).card * ((T i).card:ℝ)) < 1 := by
    refine lt_of_le_of_lt (sum_le_sum ?_) (telescope d)
    intro i hi
    have hh := mem_range.mp hi
    apply (div_le_div_iff₀ (by exact_mod_cast hw' i hh) (by exact_mod_cast Hpos i)).mpr
    rw [one_mul]
    exact_mod_cast hl i hh
  obtain ⟨s,hsim⟩ := simultaneous A T
    (fun i _ x hx => by have := (hQ x (hs i x hx)).2; omega) hw' hc
  choose! x hmem ht using hsim
  have hmem' : ∀ i < d, x i ∈ Q := fun i hi => hs i _ (hmem i hi)
  refine ⟨x,hmem',?_⟩
  apply gap (a:=a) (s:=s) (R:=fun i => X/cells B i) (u:=roof B W)
  · intro i hi
    exact ⟨(hQ _ (hmem' i hi)).2,hmod _ (hmem' i hi) _ ha,
      diameter (cells_pos hB i) (hQ _ (hmem' i hi)).1 (hQ _ ha).1 (mem_filter.mp (hmem i hi)).2⟩
  · have := (hQ a ha).1
    rw [mul_assoc] at hrad
    omega
  · exact fun i hi => (target_info hB hp hi).2 _ (ht i hi)
  · rwa [sum_roof]

#print axioms pooled
end
end GN53.General
