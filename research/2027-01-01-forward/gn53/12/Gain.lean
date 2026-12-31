import Longer
namespace GN53.Slots

-- Uniformly valid even when division rounds to zero.
theorem gain_rounding (h c a : ℕ) (hc : 0<c) (ha : c ≤ 3^a) :
    2*Nat.log 3 h ≤ Nat.log 3 (h^2/c)+a := by
  by_cases hz : h=0
  · simp [hz]
  have h1 : 3^(2*Nat.log 3 h) ≤ h^2 := by
    rw [mul_comm 2,pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_log_le_self 3 hz) 2
  have h2 : h^2 < (h^2/c + 1)*c :=
    (Nat.div_lt_iff_lt_mul hc).mp (Nat.lt_succ_self _)
  have h3 : h^2/c+1 ≤ 3^(Nat.log 3 (h^2/c)+1) := Nat.lt_pow_succ_log_self (by decide) _
  have h4 : 3^(2*Nat.log 3 h) < 3^(Nat.log 3 (h^2/c)+a+1) := by
    rw [Nat.add_right_comm,pow_add 3 (Nat.log 3 (h^2/c)+1)]
    exact (h1.trans_lt h2).trans_le (Nat.mul_le_mul h3 ha)
  by_contra! h
  exact h4.not_ge (Nat.pow_le_pow_right (by decide) h)

theorem gains (k : ℕ) :
    slots k + 2 * Nat.log 3 (height k) ≤ longer k (height k^2/6000) + 8 ∧
    slots k + 2 * Nat.log 3 (height k) ≤ longer k (max (height k) (height k^2/4)) + 2 := by
  have h := gain_rounding (height k) 6000 8 (by decide) (by decide)
  have h' := gain_rounding (height k) 4 2 (by decide) (by decide)
  have hmax := Nat.log_mono_right (b:=3) (le_max_right (height k) (height k^2/4))
  unfold longer
  omega
#print axioms gains
end GN53.Slots
