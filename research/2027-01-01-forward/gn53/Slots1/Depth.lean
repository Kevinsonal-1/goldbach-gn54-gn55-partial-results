import Packing
namespace GN53.Slots
open Finset Packets
set_option maxHeartbeats 1300000

def denom (k : ℕ) := 16384*(k+1)^5
def depth (k : ℕ) := Nat.log 3 (2^k / denom k)

lemma sizes {k : ℕ} (hk : 2200 ≤ k) :
    4*(k+1) ≤ len k ∧ 16*(k+1)*len k ≤ 2^k ∧ 2^k ≤ 64*(k+1)*len k := by
  obtain ⟨_,ha,hb⟩ := arithmetic hk
  have h0 := (width_info hk).1.trans (show width k ≤ lower k from Nat.div_le_self _ _)
  have h1 : 1 ≤ len k := by omega
  have hs := step_bounds k
  have h2 : XL k < 32*step k*(len k+1) := Nat.lt_mul_div_succ _ (by omega : 0 < 32*step k)
  have h3 := Nat.mul_le_mul (show 32*step k ≤ 64*(k+1) by omega)
    (show len k+1 ≤ 2*len k by omega)
  unfold XL at h2
  exact ⟨by omega,hb,by linarith only [h2,h3]⟩

theorem depth_bounds {k : ℕ} (hk : 2200 ≤ k) :
    2 ≤ depth k ∧ depth k ≤ k ∧ 3^(depth k)*denom k ≤ 2^k ∧
    2^k < 3^(depth k+1)*denom k := by
  obtain ⟨_,ha,hb⟩ := arithmetic hk
  have h9 : 3^2 ≤ 2^k / denom k := by
    refine (Nat.le_div_iff_mul_le (by unfold denom; positivity)).mpr ?_
    have h27 : 3^3 ≤ (3:ℕ)^(k/3-2) := Nat.pow_le_pow_right (by decide) (by omega)
    have hh := Nat.mul_le_mul_left (16*(k+1)) (Nat.mul_le_mul_left 4
      ((scale_bounds k).1.le.trans (le_refl _)))
    have ht := Nat.mul_le_mul_left (16*(k+1)) ha
    have hn := Nat.mul_le_mul_left (16*(k+1)*4*128*(k+1)^4) h27
    unfold denom
    unfold scale at hh
    linarith only [ht,hh,hb,hn,show 0 < (k+1)^5 by positivity]
  have hp : 2^k / denom k ≠ 0 := by omega
  refine ⟨Nat.le_log_of_pow_le (by decide) h9,?_,
    (Nat.le_div_iff_mul_le (by unfold denom; positivity)).mp (Nat.pow_log_le_self 3 hp),?_⟩
  · have h := Nat.log_mono_right (b:=3) ((Nat.div_le_self (2^k) (denom k)).trans
      (Nat.pow_le_pow_left (by decide : 2 ≤ 3) k))
    rwa [Nat.log_pow (by decide)] at h
  · exact (Nat.div_lt_iff_lt_mul (by unfold denom; positivity)).mp
      (Nat.lt_pow_succ_log_self (by decide) _)

theorem logarithmic_loss {k : ℕ} (hk : 2200 ≤ k) :
    Nat.log 3 (2^k) ≤ depth k + 5 * Nat.log 3 k + 14 := by
  have hk3 := Nat.lt_pow_succ_log_self (b:=3) (by decide) k
  have hden : denom k ≤ 3^(9+5*Nat.log 3 k + 5) := by
    calc
      _ ≤ 3^9*(3^(Nat.log 3 k+1))^5 :=
        Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left hk3 5)
      _ = _ := by rw [←pow_mul,←pow_add]; congr 1; omega
  have hh := (depth_bounds hk).2.2.2.trans_le (Nat.mul_le_mul_left _ hden)
  rw [←pow_add] at hh
  have hh' := Nat.log_lt_of_lt_pow (by positivity) hh
  omega

#print axioms depth_bounds
#print axioms logarithmic_loss
end GN53.Slots

