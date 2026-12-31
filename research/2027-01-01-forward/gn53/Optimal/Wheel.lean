import Mathlib
namespace GN53.Slots
open Finset
set_option maxHeartbeats 1200000

-- Lift the unit residues modulo a divisor, with at most d lifts per class.
lemma lift_units {m d : ℕ} (hm : 0 < m) (hd : d ∣ m) :
    m.totient ≤ d*(m/d).totient := by
  let q := m/d
  have hq : d*q=m := Nat.mul_div_cancel' hd
  have hq0 : 0 < q := Nat.pos_of_mul_pos_left (hq.symm ▸ hm : 0 < d*q)
  have hqm : q ∣ m := ⟨d, by rw [mul_comm]; exact hq.symm⟩
  rw [Nat.totient_eq_card_coprime,Nat.totient_eq_card_coprime]
  conv_rhs => lhs; rw [←card_range d]
  rw [←card_product]
  refine card_le_card_of_injOn (fun x => (x/q,x%q)) ?_ ?_
  · intro x hx
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    apply mem_product.mpr
    refine ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul hq0).mpr (hq.symm ▸ mem_range.mp hx)),
      mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq0),?_⟩⟩
    change q.Coprime (x%q)
    rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm,←Nat.gcd_rec]
    exact Nat.Coprime.of_dvd_left hqm hx'
  · intro x _ y _ he
    obtain ⟨h1,h2⟩ := Prod.mk.inj he
    have hh := Nat.mod_add_div x q
    rw [h1,h2,Nat.mod_add_div] at hh
    exact hh.symm

theorem harmonic_units {m l : ℕ} (hm : 0 < m) (hl : l.factorial ∣ m) :
    Real.log ((l+1:ℕ):ℝ) * m.totient ≤ m := by
  have hd (i : ℕ) (hi : i ∈ Icc 1 l) : i ∣ m :=
    (Nat.dvd_factorial (mem_Icc.mp hi).1 (mem_Icc.mp hi).2).trans hl
  refine (mul_le_mul_of_nonneg_right (log_add_one_le_harmonic l)
    (Nat.cast_nonneg m.totient)).trans ?_
  rw [harmonic_eq_sum_Icc,Rat.cast_sum,sum_mul]
  calc
    _ ≤ ∑ i ∈ Icc 1 l, ((m/i).totient:ℝ) := by
      refine sum_le_sum ?_
      intro i hi
      rw [Rat.cast_inv,Rat.cast_natCast]
      have hi0 : (0:ℝ) < i := by exact_mod_cast (show 0 < i from (mem_Icc.mp hi).1)
      apply (inv_mul_le_iff₀ hi0).mpr
      exact_mod_cast lift_units hm (hd i hi)
    _ ≤ ∑ i ∈ m.divisors, ((m/i).totient:ℝ) :=
      sum_le_sum_of_subset_of_nonneg (fun i hi => Nat.mem_divisors.mpr ⟨hd i hi,hm.ne'⟩)
        (fun _ _ _ => Nat.cast_nonneg _)
    _ = m := by
      rw [←Nat.cast_sum,Nat.sum_div_divisors,Nat.sum_totient]

def height (k : ℕ) := Nat.log 2 (Nat.log 2 k) / 2
def wheel (k : ℕ) := (2^(height k)).factorial
def modulus (k : ℕ) := wheel k * (k / wheel k + 1)

theorem wheel_bound {k : ℕ} (hk : 2200 ≤ k) : wheel k ≤ k := by
  let u := height k
  have h : 2*u ≤ Nat.log 2 (Nat.log 2 k) := by unfold u height; omega
  have hl : 0 < Nat.log 2 k := Nat.log_pos (by decide) (by omega)
  have hh : u*2^u ≤ Nat.log 2 k := by
    calc
      _ ≤ 2^u*2^u := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
      _ = 2^(2*u) := by rw [←pow_add,two_mul]
      _ ≤ _ := (Nat.pow_le_pow_right (by decide) h).trans (Nat.pow_log_le_self _ hl.ne')
  refine (Nat.factorial_le_pow (2^u)).trans ?_
  rw [←pow_mul]
  exact (Nat.pow_le_pow_right (by decide) hh).trans (Nat.pow_log_le_self _ (by omega))

theorem sparse_units {k : ℕ} (hk : 2200 ≤ k) :
    k < modulus k ∧ modulus k ≤ 2*k ∧ height k * (modulus k).totient ≤ 4*k := by
  have hl : k < modulus k := Nat.lt_mul_div_succ k (Nat.factorial_pos _)
  have hu : modulus k ≤ 2*k := by
    unfold modulus
    rw [mul_add,mul_one]
    have := Nat.mul_div_le k (wheel k)
    have := wheel_bound hk
    omega
  refine ⟨hl,hu,?_⟩
  have h0 : 0 < modulus k := by omega
  have h := harmonic_units (l:=2^(height k)) h0 (dvd_mul_right (wheel k) _)
  have h1 : ((height k):ℝ)/2 ≤ Real.log (((2^height k+1):ℕ):ℝ) := by
    refine le_trans ?_ (Real.log_le_log (by positivity : 0 < ((2^height k:ℕ):ℝ))
      (by exact_mod_cast Nat.le_succ _))
    rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
    nlinarith [Real.log_two_gt_d9,Nat.cast_nonneg (α:=ℝ) (height k)]
  have h2 := (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (modulus k).totient)).trans h
  have h3 : (height k:ℝ) * (modulus k).totient ≤ 4*k := by
    linarith only [h2,show (modulus k:ℝ) ≤ 2*k by exact_mod_cast hu]
  exact_mod_cast h3

#print axioms harmonic_units
#print axioms sparse_units
end GN53.Slots

