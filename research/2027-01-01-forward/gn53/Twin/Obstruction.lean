import ProductLimit
import Bonus
namespace GN53.Slots
open Real
set_option maxHeartbeats 1800000

lemma grow_log {k m : ℕ} (hk : 2200 ≤ k) (hm : k ≤ m) :
    Real.log ((2*Nat.log 2 m:ℕ):ℝ) ≤ 5*((m/k:ℕ):ℝ)*((height k:ℝ)+1) := by
  let a := m/k
  have ha : 1 ≤ a := Nat.div_pos hm (by omega)
  have h1 : Nat.log 2 m ≤ Nat.log 2 k + a := by
    have hc : m < k*(a+1) := Nat.lt_mul_div_succ _ (by omega)
    have h : m < 2^(Nat.log 2 k+1) * 2^a :=
      hc.trans_le (Nat.mul_le_mul (Nat.lt_pow_succ_log_self (by decide) k).le
        (show a+1 ≤ 2^a from Nat.lt_two_pow_self))
    rw [←pow_add] at h
    have hh := Nat.log_lt_of_lt_pow (by omega) h
    omega
  have h2 : Nat.log 2 k < 2^(2*height k+2) := by
    refine (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Nat.log 2 k)).trans_le ?_
    exact Nat.pow_le_pow_right (by decide) (by unfold height; omega)
  have h3 : 2*Nat.log 2 m ≤ 2^(2*height k+4+a) := by
    let b := 2^(2*height k+2)
    have hb : 0 < b := by unfold b; positivity
    have ha' : a < 2^a := Nat.lt_two_pow_self
    have hb' : b ≤ b*2^a := Nat.le_mul_of_pos_right _ (by positivity)
    have ha'' : 2^a ≤ b*2^a := Nat.le_mul_of_pos_left _ hb
    rw [show 2*height k+4+a=2+(2*height k+2+a) by omega,pow_add,pow_add 2 (2*height k+2)]
    change 2 * Nat.log 2 m ≤ 4*(b*2^a)
    change Nat.log 2 k < b at h2
    omega
  have hl : 0 < Nat.log 2 m := Nat.log_pos (by decide) (by omega)
  have hh : (2*height k+4+a:ℕ) ≤ 5*a*(height k+1) := by
    have hx := Nat.le_mul_of_pos_left (height k) ha
    linarith
  refine (Real.log_le_log (by positivity) (show ((2*Nat.log 2 m:ℕ):ℝ) ≤
    (2:ℝ)^(2*height k+4+a) by exact_mod_cast h3)).trans ?_
  rw [Real.log_pow]
  refine le_trans (mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9])) ?_
  exact_mod_cast hh

theorem unit_limit {k m : ℕ} (hk : 2200 ≤ k) (hm : k ≤ m) :
    k ≤ 180*(height k+1)*m.totient := by
  have hh := product_limit (hk.trans hm)
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (grow_log hk hm) (by norm_num : (0:ℝ) ≤ 36))
    (Nat.cast_nonneg m.totient)
  have ht : m ≤ 36*(5*(m/k)*(height k+1))*m.totient := by exact_mod_cast hh.trans h
  have ha : 0 < m/k := Nat.div_pos hm (by omega)
  apply le_of_mul_le_mul_right _ ha
  linarith only [ht,Nat.mul_div_le m k]

-- This tests the sufficient population inequality alone. It is not a
-- necessary condition for slots, nor an assertion about the actual pool.
theorem one_class_limit {k m d : ℕ} (hk : 2200 ≤ k) (hm : k ≤ m)
    (budget : m.totient*(3^d-1)*(k+1)^3 ≤ 2^k) :
    d ≤ boosted 1 k + 17 := by
  by_cases hd : d = 0
  · omega
  have hu := unit_limit hk hm
  have hs : k+1 ≤ 360*(height k+1)*m.totient := by linarith
  have ht : 3^d ≤ 2*(3^d-1) := by
    have := Nat.pow_le_pow_right (by decide : 0 < 3) (show 1 ≤ d by omega)
    omega
  have hw : 3^d*(k+1)^4 ≤ 720*(height k+1)*2^k := by
    have h := Nat.mul_le_mul_right ((k+1)^3) (Nat.mul_le_mul ht hs)
    linarith only [h,Nat.mul_le_mul_left (720*(height k+1)) budget]
  have hb : height k+1 ≤ 3^(bonus 1 k+1) := by
    unfold bonus
    rw [Nat.div_one]
    exact Nat.lt_pow_succ_log_self (by decide) _
  have hn := (slots_bounds hk).2.2.2.le
  unfold factor at hn
  have hj := hw.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 720 hb) hn)
  have hpow : 3^d ≤ 3^(boosted 1 k + 17) := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (k+1)^4)
    refine hj.trans ?_
    unfold boosted
    rw [pow_succ 3 (bonus 1 k),pow_succ 3 (slots k),pow_add 3 (slots k + bonus 1 k),pow_add 3 (slots k) (bonus 1 k)]
    linarith only [Nat.zero_le ((3:ℕ)^(slots k)*3^(bonus 1 k)*(k+1)^4)]
  exact le_of_not_gt (fun h => hpow.not_gt (Nat.pow_lt_pow_right (by decide) h))
#print axioms unit_limit
#print axioms one_class_limit
end GN53.Slots


