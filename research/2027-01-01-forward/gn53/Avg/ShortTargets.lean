import SparseDegree
/- Smaller target intervals than Targets.lean, adapted for averaging over
   all anchors instead of discarding every anchor with a small fibre. -/
namespace GN53.General.Sparse.Avg
open Finset
set_option maxHeartbeats 1500000
noncomputable section

def F (i : ℕ) := 208+144*i+49*i^2+10*i^3+i^4
lemma step (i : ℕ) : H i ^ 2 + F (i+1) = 2*F i := by
  unfold F H
  ring

def mass (B W : ℕ) : ℕ → ℕ
| 0 => 0
| i+1 => (B+1)*mass B W i + W * (H i)^2

def roof (B W i : ℕ) := B*mass B W i + W*(H i)^2

lemma sum_roof (B W d : ℕ) : ∑ i ∈ range d, roof B W i = mass B W d := by
  induction d with
  | zero => simp [mass]
  | succ d ih =>
    rw [sum_range_succ,ih]
    unfold roof
    rw [mass]
    ring

lemma total {B : ℕ} (hB : 1 ≤ B) (W d : ℕ) :
    mass B W d + W*F d ≤ 208*W*(B+1)^d := by
  induction d with
  | zero => simp [mass,F,mul_comm]
  | succ d ih =>
    rw [mass,add_assoc,← mul_add,step]
    have h := Nat.mul_le_mul_left W (Nat.mul_le_mul_right (F d) (show 2 ≤ B+1 by omega))
    rw [pow_succ]
    nlinarith [Nat.mul_le_mul_right (B+1) ih]

variable {P : ℕ} [Fact (Nat.Prime P)]
def target (P B W i : ℕ) := (Ioc (B * mass B W i) (roof B W i)).image
  (fun x : ℕ => (x : ZMod P))

lemma target_info {d B W : ℕ} (hB : 1 ≤ B) (hp : B * mass B W d < P) {i : ℕ} (hi : i < d) :
    (target P B W i).card = W*(H i)^2 ∧
    ∀ z ∈ target P B W i, B * ∑ j ∈ range i, roof B W j < z.val ∧ z.val ≤ roof B W i := by
  have hl : roof B W i < P := by
    have h := single_le_sum (f:=roof B W) (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)
    rw [sum_roof] at h
    exact h.trans_lt ((Nat.le_mul_of_pos_left _ hB).trans_lt hp)
  have hval (x : ℕ) (hx : x ∈ Ioc (B * mass B W i) (roof B W i)) :
      (x : ZMod P).val = x := ZMod.val_natCast_of_lt ((mem_Ioc.mp hx).2.trans_lt hl)
  constructor
  · unfold target
    rw [card_image_of_injOn,Nat.card_Ioc]
    · simp [roof]
    · intro x hx y hy he
      change (x:ZMod P) = y at he
      rw [← hval x hx,← hval y hy,he]
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    rw [sum_roof,hval x hx]
    exact mem_Ioc.mp hx

#print axioms target_info
#print axioms total
end
end GN53.General.Sparse.Avg
