import SparseSelect
/- Adapted from Universal.pooled with eightfold target widths. -/
namespace GN53.General.Sparse
open Finset
noncomputable section
set_option maxHeartbeats 1600000

def demand (B d : ℕ) := 418816 * B^2 * (B+1)^d

def Free (C : ℕ → ℕ → Prop) (Q : Finset ℕ) (B d k X : ℕ) :=
  ∃ x : ℕ → ℕ, (∀ i < d, x i ∈ Q) ∧
    (∀ i < d, ∀ j < d, i ≠ j → x i ≠ x j ∧ ¬ C (x i) (x j)) ∧ Wide B d k X x

theorem sparse_at (C : ℕ → ℕ → Prop) {a B d k X : ℕ} {Q : Finset ℕ}
    (hB : 0 < B) (hk : 0 < k)
    (hQ : ∀ x ∈ Q, X ≤ x ∧ x ≤ 2*X)
    (hmod : ∀ x ∈ Q, ∀ a ∈ Q, x%k = a%k)
    (hn : demand B d < Q.card)
    (ha : a ∈ Q) (hrad : B*(∑ i ∈ range d, X / cells B i)+k ≤ a)
    (hf : ∀ i < d, Q.card < (fibre Q X (cells B i) a).card * (2*B*H i^2))
    (he : energy C (fun i => fibre Q X (cells B i) a) d ≤ 1/8) :
    Free C Q B d k X := by
  have hq : 0 < Q.card := by omega
  let A := fun i => fibre Q X (cells B i) a
  have hs (i : ℕ) (x : ℕ) (hx : x ∈ A i) : x ∈ Q := (mem_filter.mp hx).1
  obtain ⟨P,hbig,hprime⟩ := Nat.exists_infinite_primes (2*X+Q.card+1)
  let _ : Fact (Nat.Prime P) := ⟨hprime⟩
  let W := 16*B*(P/Q.card+1)
  have hw : W * Q.card ≤ 32*B*P := by
    have hh : (P/Q.card+1)*Q.card ≤ 2*P := by
      rw [add_mul,one_mul]
      have := Nat.div_mul_le_self P Q.card
      omega
    unfold W
    rw [mul_assoc (16*B)]
    exact (Nat.mul_le_mul_left (16*B) hh).trans_eq (by ring)
  have hp : B * mass B W d < P := by
    have hm := (Nat.le_add_right _ _).trans (total hB W d)
    apply (Nat.mul_lt_mul_right hq).mp
    calc
      _ ≤ B * (13088*W*(B+1)^d) * Q.card := by gcongr
      _ = B * 13088 * (B+1)^d * (W * Q.card) := by ring
      _ ≤ B * 13088 * (B+1)^d * (32*B*P) := by gcongr
      _ = P * demand B d := by unfold demand; ring
      _ < _ := Nat.mul_lt_mul_of_pos_left hn hprime.pos
  let T := target P B W
  have hl (i : ℕ) (hi : i < d) : P * (8*H i) ≤ (A i).card * (T i).card := by
    have hi' : P < Q.card*(P/Q.card+1) := Nat.lt_mul_div_succ P hq
    have hfi : Q.card < (A i).card * (2*B*H i^2) := hf i hi
    unfold T
    rw [(target_info hB hp hi).1]
    calc
      _ ≤ ((A i).card * (2*B*H i^2)) * (P/Q.card+1) * (8*H i) :=
        Nat.mul_le_mul_right _ (hi'.le.trans (Nat.mul_le_mul_right _ hfi.le))
      _ = _ := by unfold W; ring
  have hw' (i : ℕ) (hi : i < d) : 0 < (A i).card * (T i).card :=
    (Nat.mul_pos hprime.pos (Nat.mul_pos (by decide) (Hpos i))).trans_le (hl i hi)
  have hc : ∑ i ∈ range d, (P:ℝ) / wt (A i) (T i) < 1/8 := by
    have hb := mul_lt_mul_of_pos_left (telescope d) (show (0:ℝ)<1/8 by norm_num)
    rw [mul_one,mul_sum] at hb
    refine lt_of_le_of_lt (sum_le_sum ?_) hb
    intro i hi
    have hh := mem_range.mp hi
    rw [div_mul_div_comm,one_mul]
    apply (div_le_div_iff₀ (by unfold wt; exact_mod_cast hw' i hh)
      (by have := Hpos i; positivity)).mpr
    rw [one_mul]
    unfold wt
    exact_mod_cast hl i hh
  obtain ⟨s,x,hm,hnc⟩ := sparse_select C A T
    (fun i _ x hx => by have := (hQ x (hs i x hx)).2; omega)
    (fun i hi => by unfold wt; exact_mod_cast hw' i hi) hc he
  have hmem (i : ℕ) (hi : i < d) := (hm i hi).1
  have ht (i : ℕ) (hi : i < d) := (hm i hi).2
  have hmem' : ∀ i < d, x i ∈ Q := fun i hi => hs i _ (hmem i hi)
  suffices hw : Wide B d k X x by
    refine ⟨x,hmem',?_,hw⟩
    intro i hi j hj hn
    have hd := distinct hB hk hw hi hj hn
    exact ⟨hd,hnc _ hi _ hj hn hd⟩
  apply gap (a:=a) (s:=s) (R:=fun i => X/cells B i) (u:=roof B W)
  · intro i hi
    exact ⟨(hQ _ (hmem' i hi)).2,hmod _ (hmem' i hi) _ ha,
      diameter (cells_pos hB i) (hQ _ (hmem' i hi)).1 (hQ _ ha).1 (mem_filter.mp (hmem i hi)).2⟩
  · exact hrad
  · exact fun i hi => (target_info hB hp hi).2 _ (ht i hi)
  · rwa [sum_roof]

theorem sparse (C : ℕ → ℕ → Prop) {B d k X : ℕ} {Q : Finset ℕ}
    (hB : 0 < B) (hk : 0 < k) (hx : 2*k ≤ X)
    (hQ : ∀ x ∈ Q, X ≤ x ∧ x ≤ 2*X)
    (hmod : ∀ x ∈ Q, ∀ a ∈ Q, x%k = a%k)
    (hn : demand B d < Q.card)
    (he : ∀ a ∈ Q, (∀ i < d, Q.card < (fibre Q X (cells B i) a).card * (2*B*H i^2)) →
      energy C (fun i => fibre Q X (cells B i) a) d ≤ 1/8) :
    Free C Q B d k X := by
  have hq : 0 < Q.card := by omega
  obtain ⟨a,ha,hrad,hf⟩ := anchor hB (by omega) hq hQ d
  refine sparse_at C hB hk hQ hmod hn ha ?_ hf (he a ha hf)
  have := (hQ a ha).1
  rw [mul_assoc] at hrad
  omega

#print axioms sparse_at
#print axioms sparse
end
end GN53.General.Sparse
