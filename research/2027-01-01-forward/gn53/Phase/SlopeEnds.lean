import Mathlib

/- Real phase separation in the random slope manuscript.
   p is the real signed sum, q the integral part after the common phase
   cancels, lo and hi are signed real remainders. No distribution asserted. -/
namespace GN53.RandomSlope

theorem low_separated {p θ k τ lo hi : ℝ} {q : ℤ}
    (hθ : 0 < θ) (hθk : θ*k ≤ 2*τ)
    (heq : θ*p = q + lo + hi)
    (hl : 3*τ ≤ |lo|) (hh : |hi| ≤ τ)
    (hs : |lo|+3*τ < 1) : k ≤ |p| := by
  by_contra! hn
  have hb : |θ*p| < 2*τ := by rw [abs_mul,abs_of_pos hθ]; nlinarith
  have hq : |(q:ℝ)| < 1 := by
    rw [show (q:ℝ) = θ*p-lo-hi by linarith]
    linarith [abs_sub (θ*p) lo,abs_sub (θ*p-lo) hi]
  have hiq : |q| < (1:ℤ) := by exact_mod_cast hq
  have := abs_lt.mp hiq
  have hz : q = 0 := by omega
  rw [hz,Int.cast_zero,zero_add] at heq
  have hr := abs_sub (θ*p) hi
  rw [show θ*p-hi=lo by linarith] at hr
  linarith

theorem high_separated {p θ k τ hi : ℝ} {q : ℤ}
    (hθ : 0 < θ) (hθk : θ*k ≤ 2*τ) (ht : 3*τ < 1)
    (heq : θ*p = q + hi) (hh : |hi| ≤ τ) (hq : q ≠ 0) : k ≤ |p| := by
  by_contra! hn
  have hb : |θ*p| < 2*τ := by rw [abs_mul,abs_of_pos hθ]; nlinarith
  have hv : |(q:ℝ)| < 1 := by
    rw [show (q:ℝ) = θ*p-hi by linarith]
    linarith [abs_sub (θ*p) hi]
  have hiq : |q| < (1:ℤ) := by exact_mod_cast hv
  have := abs_lt.mp hiq
  omega

theorem large_moduli {p k N r : ℝ}
    (hpk : k ≤ |p|) (hp : |p| ≤ N-k) (hn : 0 ≤ N)
    (hr : N ≤ r) (z : ℤ) : k ≤ |p + z*r| := by
  by_cases hz : z=0
  · simpa [hz] using hpk
  have hu : 1 ≤ |z| := by
    by_contra! h
    have := abs_lt.mp h
    omega
  have hv : 1 ≤ |(z:ℝ)| := by exact_mod_cast hu
  have gt := abs_sub (p+z*r) p
  rw [add_sub_cancel_left,abs_mul,abs_of_nonneg (hn.trans hr)] at gt
  nlinarith

#print axioms low_separated
#print axioms high_separated
#print axioms large_moduli
end GN53.RandomSlope

