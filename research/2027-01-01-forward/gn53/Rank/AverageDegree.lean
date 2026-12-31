import MeanCost
/- Applying the average-anchor budget to complete b-choice words. -/
namespace GN53.General.Sparse.Avg
open Finset
noncomputable section
set_option maxHeartbeats 1600000

def floorSize (B d : ℕ) := 26624*B^2*(B+1)^d

theorem average_degree (C : ℕ → ℕ → Prop) {B d k X D : ℕ} {Q : Finset ℕ}
    (hb : 0 < B) (hk : 0 < k) (hx : 2*k ≤ X)
    (hQ : ∀ x ∈ Q, X ≤ x ∧ x ≤ 2*X)
    (hmod : ∀ x ∈ Q, ∀ a ∈ Q, x%k = a%k)
    (hn : floorSize B d < Q.card)
    (hD : ∀ x ∈ Q, (∑ y ∈ Q, edge C x y) ≤ D)
    (hm : 32*B*D*d^3 ≤ Q.card) :
    Free C Q B d k X := by
  have hq : 0 < Q.card := by omega
  obtain ⟨P,hbig,hprime⟩ := Nat.exists_infinite_primes (2*X+Q.card+1)
  let _ : Fact (Nat.Prime P) := ⟨hprime⟩
  let W := 64*B*(P/Q.card+1)
  have hw : W*Q.card ≤ 128*B*P := by
    have hh : (P/Q.card+1)*Q.card ≤ 2*P := by
      rw [add_mul,one_mul]
      have := Nat.div_mul_le_self P Q.card
      omega
    unfold W
    rw [mul_assoc (64*B)]
    exact (Nat.mul_le_mul_left (64*B) hh).trans_eq (by ring)
  have hp : B * mass B W d < P := by
    have ht := (Nat.le_add_right _ _).trans (total hb W d)
    apply (Nat.mul_lt_mul_right hq).mp
    calc
      _ ≤ B * (208*W*(B+1)^d) * Q.card := by gcongr
      _ = B * 208 * (B+1)^d * (W * Q.card) := by ring
      _ ≤ B * 208 * (B+1)^d * (128*B*P) := by gcongr
      _ = P * floorSize B d := by unfold floorSize; ring
      _ < _ := Nat.mul_lt_mul_of_pos_left hn hprime.pos
  have hw' : 64*B*P ≤ Q.card*W := by
    apply (Nat.mul_le_mul_left (64*B) (Nat.lt_mul_div_succ P hq).le).trans_eq
    unfold W
    ring
  obtain ⟨a,ha,hf,he⟩ := pick C hb hq (fun x h => (hQ x h).2) hp hw' hD hm
  let A := crowd Q B d X a
  have hs (i : ℕ) (x : ℕ) (hx : x ∈ A i) : x ∈ Q := (mem_filter.mp hx).1
  let T := target P B W
  have hpos (i : ℕ) (hi : i < d) : 0 < wt (A i) (T i) := by
    have hi' : 0 < (A i).card := crowdpos ha B d X i
    have ht : 0 < (T i).card := by
      unfold T
      rw [(target_info hb hp hi).1]
      have := Hpos i
      unfold W
      positivity
    unfold wt
    positivity
  obtain ⟨s,x,hh,hnc⟩ := sparse_select C A T
    (fun i _ x hx => by have := (hQ x (hs i x hx)).2; omega) hpos hf he
  have hmem' : ∀ i < d, x i ∈ Q := fun i hi => hs i _ (hh i hi).1
  suffices hw : Wide B d k X x by
    refine ⟨x,hmem',?_,hw⟩
    intro i hi j hj hn
    have hd := distinct hb hk hw hi hj hn
    exact ⟨hd,hnc _ hi _ hj hn hd⟩
  apply gap (a:=a) (s:=s) (R:=fun i => X/cap B d i) (u:=roof B W)
  · intro i hi
    exact ⟨(hQ _ (hmem' i hi)).2,hmod _ (hmem' i hi) _ ha,
      diameter (cappos hb hi) (hQ _ (hmem' i hi)).1 (hQ _ ha).1 (mem_filter.mp (hh i hi).1).2⟩
  · have := radius (show 0 < X by omega) B d
    have := (hQ a ha).1
    omega
  · exact fun i hi => (target_info hb hp hi).2 _ (hh i hi).2
  · rwa [sum_roof]

#print axioms average_degree
end
end GN53.General.Sparse.Avg
