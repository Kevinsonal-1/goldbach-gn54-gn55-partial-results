import Mathlib
section
/- Sieve prefix reproduced from the local verified
Conjectures.Goldbach.FixedEvenGoldbachMultipleIntervalUpperSieve
(e77585cc2f11f8ba8aa86e147449303182af5d9cb7433e22dc9a383cd22d0f55).
Its original attribution follows. The short interval specialization
adapts its last proof to H >= sqrt(N) and an arbitrary positive even m. -/
/-!
The Selberg weights, residue counts and cutoff estimates are adapted from
`Conjectures.Goldbach.CentralSieveUpper`, which incorporates the OpenAI
`openai/math` development at revision 3344da59991ed94f9ba711217b29c1d760badfa6
under Apache-2.0.
-/

namespace FixedEvenIntervalSieve
namespace OAI
noncomputable section

open scoped BigOperators ArithmeticFunction.Moebius
open Finset ArithmeticFunction

namespace Problem337.SelbergOptimal

/-- Complementation turns a sum over multiples among divisors into a divisor sum. -/
theorem sum_multiples_complement (P l : ℕ) (hP : P ≠ 0) (hl : l ∣ P)
    (f : ℕ → ℝ) :
    (∑ d ∈ P.divisors, if l ∣ d then f (P / d) else 0) =
      ∑ d ∈ (P / l).divisors, f d := by
  calc
    _ = ∑ d ∈ P.divisors, if l ∣ P / d then f d else 0 := by
      rw [← Nat.sum_div_divisors P (fun d => if l ∣ d then f (P / d) else 0)]
      apply Finset.sum_congr rfl
      intro d hd
      rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hP]
    _ = ∑ d ∈ (P / l).divisors, f d := by
      rw [← Finset.sum_filter]
      congr 1
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨hd, _⟩, hld⟩
        refine ⟨?_, Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hP) hl)
          (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hP hl)))⟩
        apply (Nat.dvd_div_iff_mul_dvd hl).2
        rw [Nat.mul_comm]
        exact (Nat.dvd_div_iff_mul_dvd hd).1 hld
      · rintro ⟨hd, _⟩
        have hdP : d ∣ P := hd.trans (Nat.div_dvd_of_dvd hl)
        refine ⟨⟨hdP, hP⟩, ?_⟩
        apply (Nat.dvd_div_iff_mul_dvd hdP).2
        rw [Nat.mul_comm]
        exact (Nat.dvd_div_iff_mul_dvd hl).1 hd

/-- Inverse of the upper divisor-sum transform, expressed through ordinary
Möbius inversion after complementing divisors. -/
def upperInverse (P : ℕ) (y : ℕ → ℝ) (d : ℕ) : ℝ :=
  ∑ x ∈ (P / d).divisorsAntidiagonal, (μ x.1 : ℝ) * y (P / x.2)

theorem sum_upperInverse (P l : ℕ) (hP : P ≠ 0) (hl : l ∣ P)
    (y : ℕ → ℝ) :
    (∑ d ∈ P.divisors, if l ∣ d then upperInverse P y d else 0) = y l := by
  let f : ℕ → ℝ := fun n =>
    ∑ x ∈ n.divisorsAntidiagonal, (μ x.1 : ℝ) * y (P / x.2)
  have hmob : ∀ n > 0, ∑ d ∈ n.divisors, f d = y (P / n) := by
    apply ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mpr
    intro n hn
    rfl
  change (∑ d ∈ P.divisors, if l ∣ d then f (P / d) else 0) = y l
  rw [sum_multiples_complement P l hP hl f]
  rw [hmob (P / l) (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hP) hl)
    (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hP hl)))]
  rw [Nat.div_div_self hl hP]

theorem upperInverse_one (P : ℕ) (hP : P ≠ 0) (y : ℕ → ℝ) :
    upperInverse P y 1 = ∑ d ∈ P.divisors, (μ d : ℝ) * y d := by
  unfold upperInverse
  rw [Nat.div_one, Nat.sum_divisorsAntidiagonal (f := fun d e => (μ d : ℝ) * y (P / e))]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hP]

/-- The positive finite normalizing sum of the optimal Selberg weights. -/
def normalizer (s : BoundingSieve) (z : ℕ) : ℝ :=
  ∑ d ∈ s.prodPrimes.divisors, if d ≤ z then s.selbergTerms d else 0

theorem normalizer_pos (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) :
    0 < normalizer s z := by
  apply Finset.sum_pos'
  · intro d hd
    split_ifs
    · exact (s.selbergTerms_pos (Nat.dvd_of_mem_divisors hd)).le
    · exact le_rfl
  · refine ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, s.prodPrimes_ne_zero⟩, ?_⟩
    rw [ite_eq_left hz]
    exact s.selbergTerms_pos (one_dvd _)

/-- The diagonal coordinates attaining the constrained minimum. -/
def optimalDiagonal (s : BoundingSieve) (z d : ℕ) : ℝ :=
  if d ≤ z then (μ d : ℝ) * s.selbergTerms d / normalizer s z else 0

/-- Selberg weights obtained by upper Möbius inversion. -/
def optimalWeight (s : BoundingSieve) (z d : ℕ) : ℝ :=
  if d ∣ s.prodPrimes then
    upperInverse s.prodPrimes (optimalDiagonal s z) d / s.nu d else 0

theorem optimalWeight_transform (s : BoundingSieve) (z l : ℕ)
    (hl : l ∣ s.prodPrimes) :
    (∑ d ∈ s.prodPrimes.divisors,
      if l ∣ d then s.nu d * optimalWeight s z d else 0) =
      optimalDiagonal s z l := by
  calc
    _ = ∑ d ∈ s.prodPrimes.divisors,
        if l ∣ d then upperInverse s.prodPrimes (optimalDiagonal s z) d else 0 := by
      apply Finset.sum_congr rfl
      intro d hd
      have hdP := Nat.dvd_of_mem_divisors hd
      rw [optimalWeight, ite_eq_left hdP]
      have hnu := s.nu_ne_zero hdP
      congr 1
      field_simp
    _ = _ := sum_upperInverse _ _ s.prodPrimes_ne_zero hl _

theorem optimalWeight_one (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) :
    optimalWeight s z 1 = 1 := by
  rw [optimalWeight, ite_eq_left (one_dvd _), s.nu_mult.map_one, div_one,
    upperInverse_one _ s.prodPrimes_ne_zero]
  have hG : normalizer s z ≠ 0 := (normalizer_pos s hz).ne'
  calc
    _ = (∑ d ∈ s.prodPrimes.divisors,
        if d ≤ z then s.selbergTerms d else 0) / normalizer s z := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro d hd
      have hmu : (μ d : ℝ) ^ 2 = 1 := by
        exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree
          (s.squarefree_of_mem_divisors_prodPrimes hd)
      unfold optimalDiagonal
      split_ifs with he
      · rw [mul_div_assoc, ← mul_assoc, ← pow_two, hmu, one_mul]
      · simp
    _ = 1 := div_self hG

/-- The diagonalized main term at the optimal weights is exactly the
reciprocal of the finite Selberg normalizer. -/
theorem mainSum_optimalWeight (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) :
    s.mainSum (BoundingSieve.lambdaSquared (optimalWeight s z)) =
      1 / normalizer s z := by
  rw [s.mainSum_lambdaSquared_eq_sum_mul_sum_sq]
  have hG : normalizer s z ≠ 0 := (normalizer_pos s hz).ne'
  calc
    _ = (∑ d ∈ s.prodPrimes.divisors,
        if d ≤ z then s.selbergTerms d else 0) / normalizer s z ^ 2 := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro d hd
      have hdP := Nat.dvd_of_mem_divisors hd
      have hg : s.selbergTerms d ≠ 0 := (s.selbergTerms_pos hdP).ne'
      have hmu : (μ d : ℝ) ^ 2 = 1 := by
        exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree
          (s.squarefree_of_mem_divisors_prodPrimes hd)
      rw [optimalWeight_transform s z d hdP]
      unfold optimalDiagonal
      split_ifs with he
      · rw [div_pow, mul_pow, hmu, one_mul]
        field_simp
      · simp
    _ = 1 / normalizer s z := by
      change normalizer s z / normalizer s z ^ 2 = _
      field_simp

/-- The Selberg upper-bound sieve with its main term optimized. -/
theorem siftedSum_le (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) :
    s.siftedSum ≤ s.totalMass / normalizer s z +
      s.errSum (BoundingSieve.lambdaSquared (optimalWeight s z)) := by
  have h := s.siftedSum_le_mainSum_errSum_of_upperMoebius
    (BoundingSieve.lambdaSquared (optimalWeight s z))
    (BoundingSieve.upperMoebius_lambdaSquared _ (optimalWeight_one s hz))
  rw [mainSum_optimalWeight s hz, mul_one_div] at h
  exact h

/-- No optimal weight lies above the chosen truncation. -/
theorem optimalWeight_eq_zero_of_lt (s : BoundingSieve) {z d : ℕ} (hzd : z < d) :
    optimalWeight s z d = 0 := by
  unfold optimalWeight
  split_ifs with hdP
  · suffices upperInverse s.prodPrimes (optimalDiagonal s z) d = 0 by rw [this, zero_div]
    unfold upperInverse
    apply Finset.sum_eq_zero
    intro x hx
    have hx2 : x.2 ∣ s.prodPrimes / d :=
      Nat.dvd_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hx)
    have hxP : x.2 ∣ s.prodPrimes := hx2.trans (Nat.div_dvd_of_dvd hdP)
    have hdx : d ∣ s.prodPrimes / x.2 := by
      apply (Nat.dvd_div_iff_mul_dvd hxP).2
      rw [Nat.mul_comm]
      exact (Nat.dvd_div_iff_mul_dvd hdP).1 hx2
    have hpos : 0 < s.prodPrimes / x.2 :=
      Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero s.prodPrimes_ne_zero) hxP)
        (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hxP))
    have hlong : z < s.prodPrimes / x.2 := hzd.trans_le (Nat.le_of_dvd hpos hdx)
    simp [optimalDiagonal, not_le.mpr hlong]
  · rfl

/-- The upper inverse in the more usual sum-over-multiples form. -/
theorem upperInverse_eq_sum_multiples (P d : ℕ) (hP : P ≠ 0) (hd : d ∣ P)
    (y : ℕ → ℝ) :
    upperInverse P y d =
      ∑ e ∈ P.divisors, if d ∣ e then (μ (e / d) : ℝ) * y e else 0 := by
  unfold upperInverse
  rw [Nat.sum_divisorsAntidiagonal' (f := fun a b => (μ a : ℝ) * y (P / b)),
    ← sum_multiples_complement P d hP hd
      (fun e => (μ ((P / d) / e) : ℝ) * y (P / e))]
  apply Finset.sum_congr rfl
  intro e he
  have heP := Nat.dvd_of_mem_divisors he
  rw [Nat.div_div_self heP hP]
  split_ifs with hde
  · have hPe : 0 < P / e := Nat.div_pos
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hP) heP)
      (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hP heP))
    have hquot : (P / d) / (P / e) = e / d := by
      rw [← Nat.div_mul_div heP hde, Nat.mul_comm, Nat.mul_div_cancel _ hPe]
    rw [hquot]
  · rfl

/-- Divisor multiples are parametrized by the complementary quotient. -/
theorem sum_multiples_eq (P d : ℕ) (hP : P ≠ 0) (hd : d ∣ P)
    (f : ℕ → ℝ) :
    (∑ e ∈ P.divisors, if d ∣ e then f e else 0) =
      ∑ t ∈ (P / d).divisors, f (d * t) := by
  calc
    _ = ∑ e ∈ P.divisors, if d ∣ e then f (P / (P / e)) else 0 := by
      apply Finset.sum_congr rfl
      intro e he
      rw [Nat.div_div_self (Nat.dvd_of_mem_divisors he) hP]
    _ = ∑ t ∈ (P / d).divisors, f (P / t) :=
      sum_multiples_complement P d hP hd (fun t => f (P / t))
    _ = ∑ t ∈ (P / d).divisors, f (d * t) := by
      rw [← Nat.sum_div_divisors (P / d) (fun t => f (P / t))]
      apply Finset.sum_congr rfl
      intro t ht
      have htQ := Nat.dvd_of_mem_divisors ht
      have hQpos : 0 < P / d := Nat.div_pos
        (Nat.le_of_dvd (Nat.pos_of_ne_zero hP) hd)
        (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hP hd))
      have hQt : 0 < (P / d) / t := Nat.div_pos (Nat.le_of_dvd hQpos htQ)
        (Nat.pos_of_mem_divisors ht)
      have hprod : ((P / d) / t) * (d * t) = P := by
        calc
          _ = d * (((P / d) / t) * t) := by ring
          _ = d * (P / d) := by rw [Nat.div_mul_cancel htQ]
          _ = P := Nat.mul_div_cancel' hd
      congr 1
      conv_lhs => arg 1; rw [← hprod]
      exact Nat.mul_div_cancel_left (d * t) hQt

/-- The two Möbius signs from upper inversion collapse on squarefree divisors. -/
theorem moebius_div_mul (e d : ℕ) (he : Squarefree e) (hd : d ∣ e) :
    (μ (e / d) : ℝ) * (μ e : ℝ) = (μ d : ℝ) := by
  have hm : d * (e / d) = e := Nat.mul_div_cancel' hd
  have hcop : d.Coprime (e / d) := Nat.coprime_of_squarefree_mul (hm.symm ▸ he)
  have hmu := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
  rw [hm] at hmu
  have heq : (μ e : ℝ) = (μ d : ℝ) * (μ (e / d) : ℝ) := by exact_mod_cast hmu
  have hsquare : (μ (e / d) : ℝ) ^ 2 = 1 := by
    exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree
      (he.squarefree_of_dvd (Nat.div_dvd_of_dvd hd))
  rw [heq]
  calc
    _ = (μ d : ℝ) * (μ (e / d) : ℝ) ^ 2 := by ring
    _ = _ := by rw [hsquare, mul_one]

/-- The truncated normalizer on complementary divisors. -/
def complementNormalizer (s : BoundingSieve) (z d : ℕ) : ℝ :=
  ∑ t ∈ (s.prodPrimes / d).divisors, if t ≤ z / d then s.selbergTerms t else 0

/-- Explicit classical formula for the optimal coefficient. In particular,
the sign is the Möbius sign and the remaining factors are nonnegative. -/
theorem optimalWeight_formula (s : BoundingSieve) (z d : ℕ)
    (hd : d ∣ s.prodPrimes) :
    optimalWeight s z d = (μ d : ℝ) * s.selbergTerms d / s.nu d *
      (complementNormalizer s z d / normalizer s z) := by
  rw [optimalWeight, ite_eq_left hd,
    upperInverse_eq_sum_multiples _ _ s.prodPrimes_ne_zero hd]
  have hdpos : 0 < d := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hd)
  have hsum :
      (∑ e ∈ s.prodPrimes.divisors,
        if d ∣ e then (μ (e / d) : ℝ) * optimalDiagonal s z e else 0) =
      (μ d : ℝ) / normalizer s z *
        (s.selbergTerms d * complementNormalizer s z d) := by
    calc
      _ = (μ d : ℝ) / normalizer s z *
          (∑ e ∈ s.prodPrimes.divisors,
            if d ∣ e then (if e ≤ z then s.selbergTerms e else 0) else 0) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro e he
        by_cases hde : d ∣ e
        · rw [ite_eq_left hde, ite_eq_left hde]
          unfold optimalDiagonal
          split_ifs with hez
          · rw [mul_div_assoc, ← mul_assoc,
              moebius_div_mul e d (s.squarefree_of_mem_divisors_prodPrimes he) hde]
            ring
          · simp
        · simp [hde]
      _ = (μ d : ℝ) / normalizer s z *
          (∑ t ∈ (s.prodPrimes / d).divisors,
            if d * t ≤ z then s.selbergTerms (d * t) else 0) := by
        rw [sum_multiples_eq _ _ s.prodPrimes_ne_zero hd]
      _ = _ := by
        congr 1
        unfold complementNormalizer
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t ht
        have htQ := Nat.dvd_of_mem_divisors ht
        have hdt : d * t ∣ s.prodPrimes := by
          simpa [Nat.mul_comm] using (Nat.dvd_div_iff_mul_dvd hd).1 htQ
        have hcop : d.Coprime t := Nat.coprime_of_squarefree_mul
          (s.squarefree_of_dvd_prodPrimes hdt)
        have hiff : d * t ≤ z ↔ t ≤ z / d := by
          rw [Nat.le_div_iff_mul_le hdpos, Nat.mul_comm]
        simp only [hiff]
        split_ifs
        · exact s.selbergTerms_isMultiplicative.map_mul_of_coprime hcop
        · simp
  rw [hsum]
  ring

end Problem337.SelbergOptimal

end

end OAI

-- Upstream module OAI.NumberTheory.EgyptianFractions.SelbergWeightBound

namespace OAI
noncomputable section

open scoped BigOperators ArithmeticFunction.Moebius
open Finset

namespace Problem337.SelbergOptimal

/-- Summation over the divisors of a coprime product has no multiplicities. -/
theorem sum_coprime_divisors {a b : ℕ} (hab : a.Coprime b) (f : ℕ → ℝ) :
    (∑ d ∈ (a * b).divisors, f d) =
      ∑ e ∈ a.divisors, ∑ t ∈ b.divisors, f (e * t) := by
  rw [hab.divisors_mul]
  simp only [sum_map]
  exact (sum_attach (a.divisors ×ˢ b.divisors)
    (fun p : ℕ × ℕ => f (p.1 * p.2))).trans (sum_product _ _ _)

/-- The complementary divisor of a squarefree integer is coprime to it. -/
theorem coprime_complement (s : BoundingSieve) {d : ℕ} (hd : d ∣ s.prodPrimes) :
    d.Coprime (s.prodPrimes / d) := by
  apply Nat.coprime_of_squarefree_mul
  simpa only [Nat.mul_div_cancel' hd] using s.prodPrimes_squarefree

/-- Split the finite Selberg normalizer at a divisor of the sieving product. -/
theorem normalizer_decompose (s : BoundingSieve) (z : ℕ) {d : ℕ}
    (hd : d ∣ s.prodPrimes) :
    normalizer s z =
      ∑ e ∈ d.divisors, ∑ t ∈ (s.prodPrimes / d).divisors,
        if e * t ≤ z then s.selbergTerms e * s.selbergTerms t else 0 := by
  have hcop := coprime_complement s hd
  unfold normalizer
  conv_lhs => rw [← Nat.mul_div_cancel' hd]
  rw [sum_coprime_divisors hcop]
  apply sum_congr rfl
  intro e he
  apply sum_congr rfl
  intro t ht
  rw [s.selbergTerms_isMultiplicative.map_mul_of_coprime
    (hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors he) |>.coprime_dvd_right
      (Nat.dvd_of_mem_divisors ht))]

theorem sum_selbergTerms_divisors (s : BoundingSieve) {d : ℕ}
    (hd : d ∣ s.prodPrimes) :
    (∑ e ∈ d.divisors, s.selbergTerms e) = s.selbergTerms d / s.nu d := by
  have h := s.sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv hd
  rw [← sum_filter, Nat.divisors_filter_dvd_of_dvd s.prodPrimes_ne_zero hd] at h
  simpa only [div_eq_mul_inv] using h

/-- The positive numerator of an optimal Selberg weight is a subsum of the
normalizer, after splitting into complementary divisor coordinates. -/
theorem truncated_complement_sum_le_normalizer (s : BoundingSieve) (z : ℕ)
    {d : ℕ} (hd : d ∣ s.prodPrimes) :
    (s.selbergTerms d / s.nu d) *
        (∑ t ∈ (s.prodPrimes / d).divisors,
          if d * t ≤ z then s.selbergTerms t else 0) ≤ normalizer s z := by
  rw [← sum_selbergTerms_divisors s hd, sum_mul,
    normalizer_decompose s z hd]
  apply sum_le_sum
  intro e he
  rw [mul_sum]
  apply sum_le_sum
  intro t ht
  have heP := (Nat.dvd_of_mem_divisors he).trans hd
  have htP := (Nat.dvd_of_mem_divisors ht).trans (Nat.div_dvd_of_dvd hd)
  have he0 := (s.selbergTerms_pos heP).le
  have ht0 := (s.selbergTerms_pos htP).le
  by_cases hdt : d * t ≤ z
  · have het : e * t ≤ z :=
      (Nat.mul_le_mul_right t (Nat.le_of_dvd
        (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hd))
        (Nat.dvd_of_mem_divisors he))).trans hdt
    simp only [ite_eq_left hdt, ite_eq_left het, le_refl]
  · simp only [ite_eq_right hdt, mul_zero]
    split_ifs <;> positivity

/-- The same bound in the quotient-cutoff form used in the explicit weights. -/
theorem truncated_div_sum_le_normalizer (s : BoundingSieve) (z : ℕ)
    {d : ℕ} (hd : d ∣ s.prodPrimes) :
    (s.selbergTerms d / s.nu d) *
        (∑ t ∈ (s.prodPrimes / d).divisors,
          if t ≤ z / d then s.selbergTerms t else 0) ≤ normalizer s z := by
  have hd0 : 0 < d :=
    Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hd)
  simpa only [Nat.le_div_iff_mul_le hd0, Nat.mul_comm] using
    truncated_complement_sum_le_normalizer s z hd

/-- The normalized explicit optimal-weight expression has absolute value at
most one. This bound is independent of the local sieve dimension. -/
theorem abs_normalized_complement_le_one (s : BoundingSieve) {z : ℕ}
    (hz : 1 ≤ z) {d : ℕ} (hd : d ∣ s.prodPrimes) :
    |(μ d : ℝ) * (s.selbergTerms d / s.nu d) /
        normalizer s z *
        (∑ t ∈ (s.prodPrimes / d).divisors,
          if t ≤ z / d then s.selbergTerms t else 0)| ≤ 1 := by
  have hG := normalizer_pos s hz
  have hnu := s.nu_pos_of_dvd_prodPrimes hd
  have hg := s.selbergTerms_pos hd
  have hsum : 0 ≤ ∑ t ∈ (s.prodPrimes / d).divisors,
      if t ≤ z / d then s.selbergTerms t else 0 := by
    apply sum_nonneg
    intro t ht
    split_ifs
    · exact (s.selbergTerms_pos ((Nat.dvd_of_mem_divisors ht).trans
        (Nat.div_dvd_of_dvd hd))).le
    · exact le_rfl
  have hmu : |(μ d : ℝ)| = 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree
      (s.squarefree_of_dvd_prodPrimes hd)
  rw [abs_mul, abs_div, abs_mul, hmu, one_mul,
    abs_of_pos (div_pos hg hnu), abs_of_pos hG, abs_of_nonneg hsum]
  rw [div_mul_eq_mul_div, div_le_one hG]
  exact truncated_div_sum_le_normalizer s z hd

end Problem337.SelbergOptimal

end

end OAI

-- Upstream module OAI.NumberTheory.EgyptianFractions.SelbergErrorBound

namespace OAI
/-!
# Remainder control for the Selberg square sieve

The estimates here retain the actual local remainder.  In particular no
prime distribution hypothesis is manufactured by passing to square weights.
-/

noncomputable section

open scoped BigOperators
open Finset

namespace Problem337.SelbergError

/-- A weighted version of the divisor expansion of the square sieve. -/
theorem sum_lambdaSquared_mul (P : ℕ) (hP : P ≠ 0)
    (lam f : ℕ → ℝ) :
    (∑ d ∈ P.divisors, BoundingSieve.lambdaSquared lam d * f d) =
      ∑ a ∈ P.divisors, ∑ b ∈ P.divisors,
        lam a * lam b * f (Nat.lcm a b) := by
  have henlarge (g : ℕ → ℕ → ℕ → ℝ) :
      (∑ d ∈ P.divisors, ∑ a ∈ d.divisors, ∑ b ∈ d.divisors,
        if d = Nat.lcm a b then g a b d else 0) =
      ∑ d ∈ P.divisors, ∑ a ∈ P.divisors, ∑ b ∈ P.divisors,
        if d = Nat.lcm a b then g a b d else 0 := by
    congr! 1 with d hd
    rw [Nat.mem_divisors] at hd
    have heq : ∀ a b, (a ∣ d ∧ b ∣ d ∧ d = Nat.lcm a b) =
        (d = Nat.lcm a b) := by
      simp +contextual [← and_assoc, Nat.dvd_lcm_left, Nat.dvd_lcm_right]
    simp_rw [← Nat.divisors_filter_dvd_of_dvd hd.2 hd.1,
      sum_filter, ite_sum_zero, ← ite_and, heq]
  calc
    _ = ∑ d ∈ P.divisors, ∑ a ∈ d.divisors, ∑ b ∈ d.divisors,
        if d = Nat.lcm a b then lam a * lam b * f d else 0 := by
      simp [BoundingSieve.lambdaSquared, sum_mul]
    _ = ∑ d ∈ P.divisors, ∑ a ∈ P.divisors, ∑ b ∈ P.divisors,
        if d = Nat.lcm a b then lam a * lam b * f d else 0 := henlarge _
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro a ha
      rw [sum_comm]
      apply sum_congr rfl
      intro b hb
      have hlcm : Nat.lcm a b ∈ P.divisors :=
        Nat.mem_divisors.mpr ⟨Nat.lcm_dvd_iff.mpr
          ⟨Nat.dvd_of_mem_divisors ha, Nat.dvd_of_mem_divisors hb⟩, hP⟩
      rw [sum_ite_eq_of_mem' _ _ _ hlcm]

/-- Absolute square weights are dominated by the square weights of absolute
values.  This inequality does not assume that the original weights are positive. -/
theorem abs_lambdaSquared_le (lam : ℕ → ℝ) (d : ℕ) :
    |BoundingSieve.lambdaSquared lam d| ≤
      BoundingSieve.lambdaSquared (fun n => |lam n|) d := by
  unfold BoundingSieve.lambdaSquared
  calc
    _ ≤ ∑ a ∈ d.divisors, |∑ b ∈ d.divisors,
        if d = Nat.lcm a b then lam a * lam b else 0| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ d.divisors, ∑ b ∈ d.divisors,
        |if d = Nat.lcm a b then lam a * lam b else 0| := by
      apply sum_le_sum
      intro a ha
      exact abs_sum_le_sum_abs _ _
    _ = _ := by simp only [abs_ite, abs_mul, abs_zero]

/-- Exact local remainders can be bounded before any uniform estimate is made. -/
theorem errSum_lambdaSquared_le (s : BoundingSieve) (lam : ℕ → ℝ) :
    s.errSum (BoundingSieve.lambdaSquared lam) ≤
      ∑ a ∈ s.prodPrimes.divisors, ∑ b ∈ s.prodPrimes.divisors,
        |lam a| * |lam b| * |s.rem (Nat.lcm a b)| := by
  calc
    _ ≤ ∑ d ∈ s.prodPrimes.divisors,
        BoundingSieve.lambdaSquared (fun n => |lam n|) d * |s.rem d| := by
      apply sum_le_sum
      intro d hd
      exact mul_le_mul_of_nonneg_right (abs_lambdaSquared_le lam d) (abs_nonneg _)
    _ = _ := sum_lambdaSquared_mul s.prodPrimes
      BoundingSieve.prodPrimes_ne_zero _ _

/-- A factorizable local remainder envelope gives the usual weighted L1-square
bound for the square-sieve error. -/
theorem errSum_lambdaSquared_le_sq (s : BoundingSieve) (lam w : ℕ → ℝ)
    (hrem : ∀ a ∈ s.prodPrimes.divisors, ∀ b ∈ s.prodPrimes.divisors,
      |s.rem (Nat.lcm a b)| ≤ w a * w b) :
    s.errSum (BoundingSieve.lambdaSquared lam) ≤
      (∑ d ∈ s.prodPrimes.divisors, |lam d| * w d) ^ 2 := by
  calc
    _ ≤ ∑ a ∈ s.prodPrimes.divisors, ∑ b ∈ s.prodPrimes.divisors,
        |lam a| * |lam b| * |s.rem (Nat.lcm a b)| := errSum_lambdaSquared_le s lam
    _ ≤ ∑ a ∈ s.prodPrimes.divisors, ∑ b ∈ s.prodPrimes.divisors,
        |lam a| * |lam b| * (w a * w b) := by
      apply sum_le_sum
      intro a ha
      apply sum_le_sum
      intro b hb
      exact mul_le_mul_of_nonneg_left (hrem a ha b hb) (by positivity)
    _ = _ := by
      rw [sq, sum_mul_sum]
      apply sum_congr rfl
      intro a ha
      apply sum_congr rfl
      intro b hb
      ring

end Problem337.SelbergError

end

end OAI

-- Upstream module OAI.NumberTheory.EgyptianFractions.DivisorTupleBounds

namespace OAI
/-!
# Elementary summatory bounds for divisor tuples

These finite hyperbola estimates supply logarithmic remainder bounds for
square sieves.  They do not use a prime number theorem.
-/
noncomputable section
open scoped BigOperators
open Finset

namespace Problem337.SelbergError

/-- Ordered positive factor tuples, expressed by Dirichlet powers of zeta. -/
def divisorTupleCount (k n : ℕ) : ℕ :=
  (ArithmeticFunction.zeta ^ k) n

private lemma sum_divisorsAntidiagonal_le_rectangle (N : ℕ)
    (F : ℕ × ℕ → ℝ) (hF : ∀ x, 0 ≤ F x) :
    (∑ n ∈ Icc 1 N, ∑ x ∈ n.divisorsAntidiagonal, F x) ≤
      ∑ x ∈ Icc 1 N ×ˢ Icc 1 N, F x := by
  have hdisj : Set.PairwiseDisjoint (Icc 1 N : Finset ℕ)
      Nat.divisorsAntidiagonal := by
    intro n hn m hm hnm
    apply disjoint_left.mpr
    intro x hxn hxm
    exact hnm ((Nat.mem_divisorsAntidiagonal.mp hxn).1.symm.trans
      (Nat.mem_divisorsAntidiagonal.mp hxm).1)
  rw [← sum_biUnion hdisj]
  apply sum_le_sum_of_subset_of_nonneg
  · intro x hx
    obtain ⟨n, hn, hxn⟩ := mem_biUnion.mp hx
    obtain ⟨hprod, hn0⟩ := Nat.mem_divisorsAntidiagonal.mp hxn
    have ha : 0 < x.1 := by
      by_contra h
      have : x.1 = 0 := by omega
      simp [this] at hprod
      omega
    have hb : 0 < x.2 := by
      by_contra h
      have : x.2 = 0 := by omega
      simp [this] at hprod
      omega
    have haN : x.1 ≤ N := (Nat.le_of_dvd (by omega : 0 < n)
      ⟨x.2, hprod.symm⟩).trans (mem_Icc.mp hn).2
    have hbN : x.2 ≤ N := (Nat.le_of_dvd (by omega : 0 < n)
      ⟨x.1, by simpa [Nat.mul_comm] using hprod.symm⟩).trans (mem_Icc.mp hn).2
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨ha, haN⟩, mem_Icc.mpr ⟨hb, hbN⟩⟩
  · intro x hx hxnot
    exact hF x

/-- The harmonic norm on an initial interval is submultiplicative for
Dirichlet convolution of nonnegative arithmetic functions. -/
theorem harmonic_convolution_le (f g : ArithmeticFunction ℕ) (N : ℕ) :
    (∑ n ∈ Icc 1 N, ((f * g) n : ℝ) / n) ≤
      (∑ a ∈ Icc 1 N, (f a : ℝ) / a) *
      (∑ b ∈ Icc 1 N, (g b : ℝ) / b) := by
  calc
    _ = ∑ n ∈ Icc 1 N, ∑ x ∈ n.divisorsAntidiagonal,
        ((f x.1 : ℝ) / x.1) * ((g x.2 : ℝ) / x.2) := by
      apply sum_congr rfl
      intro n hn
      rw [ArithmeticFunction.mul_apply, Nat.cast_sum, sum_div]
      apply sum_congr rfl
      intro x hx
      have hp := (Nat.mem_divisorsAntidiagonal.mp hx).1
      rw [Nat.cast_mul, ← hp, Nat.cast_mul]
      ring
    _ ≤ ∑ x ∈ Icc 1 N ×ˢ Icc 1 N,
        ((f x.1 : ℝ) / x.1) * ((g x.2 : ℝ) / x.2) :=
      sum_divisorsAntidiagonal_le_rectangle N _ (by intro x; positivity)
    _ = _ := by rw [sum_product, sum_mul_sum]

lemma zeta_harmonic_sum (N : ℕ) :
    (∑ n ∈ Icc 1 N, (ArithmeticFunction.zeta n : ℝ) / n) =
      (harmonic N : ℝ) := by
  rw [harmonic_eq_sum_Icc, Rat.cast_sum]
  apply sum_congr rfl
  intro n hn
  have hn0 : n ≠ 0 := by have := (mem_Icc.mp hn).1; omega
  simp [ArithmeticFunction.zeta_apply_ne hn0]

/-- The harmonic sum over ordered `k`-factor tuples has at most the expected
`k` logarithmic factors. -/
theorem divisorTuple_harmonic_le (k N : ℕ) :
    (∑ n ∈ Icc 1 N, (divisorTupleCount k n : ℝ) / n) ≤
      (harmonic N : ℝ) ^ k := by
  induction k with
  | zero =>
    simp only [divisorTupleCount, pow_zero, ArithmeticFunction.one_apply]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_div, zero_div]
    by_cases hN : 1 ≤ N
    · simp [hN]
    · have : N = 0 := by omega
      simp [this]
  | succ k ih =>
    have h := harmonic_convolution_le (ArithmeticFunction.zeta ^ k)
      ArithmeticFunction.zeta N
    rw [zeta_harmonic_sum] at h
    calc
      _ ≤ (∑ n ∈ Icc 1 N, (divisorTupleCount k n : ℝ) / n) *
          (harmonic N : ℝ) := by simpa [divisorTupleCount, pow_succ] using h
      _ ≤ (harmonic N : ℝ) ^ k * (harmonic N : ℝ) :=
        mul_le_mul_of_nonneg_right ih (by rw [harmonic, Rat.cast_sum]; positivity)
      _ = _ := (pow_succ _ _).symm

/-- A uniform summatory bound, with one harmless extra logarithmic factor.
It holds also at `N = 0` and requires no squarefreeness restriction. -/
theorem divisorTuple_sum_le (k N : ℕ) :
    (∑ n ∈ Icc 1 N, (divisorTupleCount k n : ℝ)) ≤
      (N : ℝ) * (harmonic N : ℝ) ^ k := by
  calc
    _ ≤ ∑ n ∈ Icc 1 N, (N : ℝ) * ((divisorTupleCount k n : ℝ) / n) := by
      apply sum_le_sum
      intro n hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (mem_Icc.mp hn).1
      have hnN : (n : ℝ) ≤ N := by exact_mod_cast (mem_Icc.mp hn).2
      rw [← mul_div_assoc, le_div_iff₀ hn0]
      nlinarith [show (0 : ℝ) ≤ divisorTupleCount k n by positivity]
    _ = (N : ℝ) * ∑ n ∈ Icc 1 N, (divisorTupleCount k n : ℝ) / n :=
      (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (divisorTuple_harmonic_le k N) (by positivity)

/-- At a prime, there are exactly `k` ordered `k`-factor tuples. -/
theorem divisorTupleCount_prime (k p : ℕ) (hp : p.Prime) :
    divisorTupleCount k p = k := by
  induction k with
  | zero => simp [divisorTupleCount, hp.ne_one]
  | succ k ih =>
    have h1 : (ArithmeticFunction.zeta ^ k) 1 = 1 :=
      ArithmeticFunction.isMultiplicative_zeta.pow.1
    change (ArithmeticFunction.zeta ^ (k + 1)) p = k + 1
    rw [pow_succ, ArithmeticFunction.mul_zeta_apply, hp.divisors]
    change (ArithmeticFunction.zeta ^ k) p = k at ih
    simp [hp.ne_one.symm, h1, ih, Nat.add_comm]

/-- A squarefree number has one independent choice among `k` tuple positions
for every prime factor. -/
theorem divisorTupleCount_squarefree (k n : ℕ) (hn : Squarefree n) :
    divisorTupleCount k n = k ^ n.primeFactors.card := by
  have hmult := (ArithmeticFunction.isMultiplicative_zeta.pow
    (k := k)).prod_primeFactors hn
  change (ArithmeticFunction.zeta ^ k) n = _
  rw [← hmult]
  calc
    _ = ∏ p ∈ n.primeFactors, k := by
      apply prod_congr rfl
      intro p hp
      exact divisorTupleCount_prime k p (Nat.prime_of_mem_primeFactors hp)
    _ = _ := by simp

/-- Explicit elementary logarithmic summatory majorant. -/
theorem divisorTuple_sum_le_log (k N : ℕ) :
    (∑ n ∈ Icc 1 N, (divisorTupleCount k n : ℝ)) ≤
      (N : ℝ) * (1 + Real.log N) ^ k := by
  refine (divisorTuple_sum_le k N).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact pow_le_pow_left₀ (by rw [harmonic, Rat.cast_sum]; positivity)
    (harmonic_le_one_add_log N) k

/-- A finite squarefree support has a power-of-prime-count sum bounded by
an elementary divisor-tuple sum. -/
theorem sum_squarefree_pow_le (S : Finset ℕ) (k N : ℕ)
    (hS : ∀ n ∈ S, Squarefree n) (hSN : S ⊆ Icc 1 N) :
    (∑ n ∈ S, (k : ℝ) ^ n.primeFactors.card) ≤
      (N : ℝ) * (1 + Real.log N) ^ k := by
  calc
    _ = ∑ n ∈ S, (divisorTupleCount k n : ℝ) := by
      apply sum_congr rfl
      intro n hn
      rw [divisorTupleCount_squarefree k n (hS n hn), Nat.cast_pow]
    _ ≤ ∑ n ∈ Icc 1 N, (divisorTupleCount k n : ℝ) :=
      sum_le_sum_of_subset_of_nonneg hSN (by intros; positivity)
    _ ≤ _ := divisorTuple_sum_le_log k N

end Problem337.SelbergError

end

end OAI

-- Upstream module OAI.NumberTheory.EgyptianFractions.OptimizedSelbergError

namespace OAI
noncomputable section
open scoped BigOperators ArithmeticFunction.Moebius
open Finset

namespace Problem337.SelbergOptimal

/-- The actual optimal weights have a logarithmically bounded weighted mass.
This uses the sharp coefficient bound, not the crude inverse-density estimate. -/
theorem optimalWeight_primeFactor_mass_le (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) :
    (∑ d ∈ s.prodPrimes.divisors, |optimalWeight s z d| *
      (2 : ℝ) ^ d.primeFactors.card) ≤ (z : ℝ) * (1 + Real.log z) ^ 2 := by
  calc
    _ ≤ ∑ d ∈ s.prodPrimes.divisors,
        if d ≤ z then (2 : ℝ) ^ d.primeFactors.card else 0 := by
      apply sum_le_sum
      intro d hd
      by_cases hdz : d ≤ z
      · rw [ite_eq_left hdz]
        have hw : |optimalWeight s z d| ≤ 1 := by
          rw [optimalWeight_formula s z d (Nat.dvd_of_mem_divisors hd)]
          convert abs_normalized_complement_le_one s hz (Nat.dvd_of_mem_divisors hd) using 1
          unfold complementNormalizer
          congr 1
          ring
        simpa using mul_le_mul_of_nonneg_right hw
          (by positivity : 0 ≤ (2 : ℝ) ^ d.primeFactors.card)
      · rw [ite_eq_right hdz, optimalWeight_eq_zero_of_lt s (lt_of_not_ge hdz)]
        simp
    _ = ∑ d ∈ s.prodPrimes.divisors.filter (fun d => d ≤ z),
        (2 : ℝ) ^ d.primeFactors.card := (sum_filter _ _).symm
    _ ≤ _ := SelbergError.sum_squarefree_pow_le _ 2 z
      (fun d hd => s.squarefree_of_mem_divisors_prodPrimes (mem_filter.mp hd).1)
      (by
        intro d hd
        obtain ⟨hdP, hdz⟩ := mem_filter.mp hd
        exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hdP, hdz⟩)

/-- A dimension-two local remainder envelope gives an explicit logarithmic
error for the constructed optimal Selberg weights. -/
theorem errSum_optimalWeight_le_log (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z)
    (hrem : ∀ a ∈ s.prodPrimes.divisors, ∀ b ∈ s.prodPrimes.divisors,
      |s.rem (Nat.lcm a b)| ≤
        (2 : ℝ) ^ a.primeFactors.card * (2 : ℝ) ^ b.primeFactors.card) :
    s.errSum (BoundingSieve.lambdaSquared (optimalWeight s z)) ≤
      (z : ℝ) ^ 2 * (1 + Real.log z) ^ 4 := by
  calc
    _ ≤ (∑ d ∈ s.prodPrimes.divisors, |optimalWeight s z d| *
        (2 : ℝ) ^ d.primeFactors.card) ^ 2 :=
      SelbergError.errSum_lambdaSquared_le_sq s (optimalWeight s z)
        (fun d => (2 : ℝ) ^ d.primeFactors.card) hrem
    _ ≤ ((z : ℝ) * (1 + Real.log z) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (sum_nonneg (by intros; positivity))
        (optimalWeight_primeFactor_mass_le s hz) 2
    _ = _ := by ring

/-- Fully optimized finite Selberg inequality with explicit logarithmic error. -/
theorem siftedSum_le_log_error (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z)
    (hrem : ∀ a ∈ s.prodPrimes.divisors, ∀ b ∈ s.prodPrimes.divisors,
      |s.rem (Nat.lcm a b)| ≤
        (2 : ℝ) ^ a.primeFactors.card * (2 : ℝ) ^ b.primeFactors.card) :
    s.siftedSum ≤ s.totalMass / normalizer s z +
      (z : ℝ) ^ 2 * (1 + Real.log z) ^ 4 :=
  (siftedSum_le s hz).trans
    (add_le_add le_rfl (errSum_optimalWeight_le_log s hz hrem))

end Problem337.SelbergOptimal

end

end OAI

-- Upstream module OAI.NumberTheory.EgyptianFractions.GoldbachSieveLocal

namespace OAI
/-!
Finite local arithmetic for a possible binary Goldbach sieve.  These results
count roots of the polynomial `x * (u - x)` and provide its multiplicative local
density.  They do not assert any prime-pair bound or positive density of Goldbach
numbers.
-/

noncomputable section

open scoped BigOperators

namespace Problem337

/-- Residue classes removed by the binary Goldbach sieve. -/
def GoldbachSieveRoot (u d : ℕ) :=
  {x : ZMod d // x * ((u : ZMod d) - x) = 0}

/-- Local number of roots of `x * (u - x)` modulo `d`. -/
def goldbachSieveRootCount (u d : ℕ) : ℕ :=
  Nat.card (GoldbachSieveRoot u d)

/-- The Chinese remainder theorem separates the local root conditions. -/
def goldbachSieveRootEquiv (u a b : ℕ) (hab : a.Coprime b) :
    GoldbachSieveRoot u (a * b) ≃
      GoldbachSieveRoot u a × GoldbachSieveRoot u b := by
  let e := ZMod.chineseRemainder hab
  apply (Equiv.subtypeEquiv e.toEquiv ?_).trans Equiv.subtypeProdEquivProd
  intro x
  change x * ((u : ZMod (a * b)) - x) = 0 ↔
    (e x).1 * ((u : ZMod a) - (e x).1) = 0 ∧
      (e x).2 * ((u : ZMod b) - (e x).2) = 0
  have h := e.injective.eq_iff (a := x * ((u : ZMod (a * b)) - x)) (b := 0)
  simpa only [map_mul, map_sub, map_natCast, map_zero, Prod.mk_zero_zero,
    Prod.mul_def, Prod.sub_def, Prod.fst_natCast, Prod.snd_natCast,
    Prod.mk.injEq, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] using h.symm

/-- Root counts are multiplicative at coprime moduli, with no distribution hypothesis. -/
theorem goldbachSieveRootCount_mul (u a b : ℕ) (hab : a.Coprime b) :
    goldbachSieveRootCount u (a * b) =
      goldbachSieveRootCount u a * goldbachSieveRootCount u b := by
  unfold goldbachSieveRootCount
  rw [Nat.card_congr (goldbachSieveRootEquiv u a b hab), Nat.card_prod]

@[simp] theorem goldbachSieveRootCount_one (u : ℕ) :
    goldbachSieveRootCount u 1 = 1 := by
  unfold goldbachSieveRootCount GoldbachSieveRoot
  have e : {x : ZMod 1 // x * ((u : ZMod 1) - x) = 0} ≃ ZMod 1 :=
    Equiv.subtypeUnivEquiv (fun x => Subsingleton.elim _ _)
  rw [Nat.card_congr e, Nat.card_zmod]

/-- At a prime, the only roots are zero and the target residue. -/
theorem goldbachSieveRootCount_prime (u p : ℕ) (hp : p.Prime) :
    goldbachSieveRootCount u p = if p ∣ u then 1 else 2 := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  have hroots : (Finset.univ.filter
      (fun x : ZMod p => x * ((u : ZMod p) - x) = 0)) = {0, (u : ZMod p)} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      mul_eq_zero, sub_eq_zero, Finset.mem_insert, Finset.mem_singleton]
    tauto
  unfold goldbachSieveRootCount GoldbachSieveRoot
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hroots]
  by_cases h : p ∣ u
  · simp [h, (ZMod.natCast_eq_zero_iff u p).mpr h]
  · have hne : (u : ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff u p).not.mpr h
    simp [h, Ne.symm hne]

/-- A finite product of distinct primes gives the product of the local counts. -/
theorem goldbachSieveRootCount_prod_primes (u : ℕ) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime) :
    goldbachSieveRootCount u (∏ p ∈ s, p) =
      ∏ p ∈ s, goldbachSieveRootCount u p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
      have hpp := hs p (Finset.mem_insert_self p s)
      have hsp : ∀ q ∈ s, q.Prime := fun q hq => hs q (Finset.mem_insert_of_mem hq)
      have hcop : p.Coprime (∏ q ∈ s, q) := by
        apply Nat.Coprime.prod_right
        intro q hq
        apply (Nat.coprime_primes hpp (hsp q hq)).mpr
        intro heq
        exact hp (heq ▸ hq)
      rw [Finset.prod_insert hp, goldbachSieveRootCount_mul u p _ hcop,
        ih hsp, Finset.prod_insert hp]

/-- Exact squarefree local factor for the binary Goldbach sieve. -/
theorem goldbachSieveRootCount_squarefree (u d : ℕ) (hd : Squarefree d) :
    goldbachSieveRootCount u d =
      ∏ p ∈ d.primeFactors, if p ∣ u then 1 else 2 := by
  calc
    goldbachSieveRootCount u d =
        goldbachSieveRootCount u (∏ p ∈ d.primeFactors, p) := by
          rw [Nat.prod_primeFactors_of_squarefree hd]
    _ = ∏ p ∈ d.primeFactors, goldbachSieveRootCount u p :=
      goldbachSieveRootCount_prod_primes u d.primeFactors
        (fun p hp => (Nat.mem_primeFactors.mp hp).1)
    _ = _ := by
      apply Finset.prod_congr rfl
      intro p hp
      exact goldbachSieveRootCount_prime u p (Nat.mem_primeFactors.mp hp).1

/-- The exact finite local root density, normalized as an arithmetic function. -/
def goldbachSieveDensity (u : ℕ) : ArithmeticFunction ℝ where
  toFun d := (goldbachSieveRootCount u d : ℝ) / (d : ℝ)
  map_zero' := by simp

@[simp] theorem goldbachSieveDensity_apply (u d : ℕ) :
    goldbachSieveDensity u d = (goldbachSieveRootCount u d : ℝ) / (d : ℝ) := rfl

/-- The finite local density has exactly the multiplicativity required by a sieve. -/
theorem goldbachSieveDensity_isMultiplicative (u : ℕ) :
    (goldbachSieveDensity u).IsMultiplicative := by
  constructor
  · simp
  · intro a b hab
    simp only [goldbachSieveDensity_apply, goldbachSieveRootCount_mul u a b hab,
      Nat.cast_mul, mul_div_mul_comm]

/-- The local density at a prime is `1/p` or `2/p`. -/
theorem goldbachSieveDensity_prime (u p : ℕ) (hp : p.Prime) :
    goldbachSieveDensity u p = if p ∣ u then 1 / (p : ℝ) else 2 / (p : ℝ) := by
  rw [goldbachSieveDensity_apply, goldbachSieveRootCount_prime u p hp]
  split_ifs <;> norm_num

/-- All prime local root densities are positive. -/
theorem goldbachSieveDensity_prime_pos (u p : ℕ) (hp : p.Prime) :
    0 < goldbachSieveDensity u p := by
  rw [goldbachSieveDensity_prime u p hp]
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  split_ifs <;> positivity

/-- At odd primes the sieve is nondegenerate. At two, this requires an even target. -/
theorem goldbachSieveDensity_prime_lt_one (u p : ℕ) (hp : p.Prime)
    (hparity : p = 2 → 2 ∣ u) : goldbachSieveDensity u p < 1 := by
  rw [goldbachSieveDensity_prime u p hp]
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  split_ifs with h
  · rw [div_lt_one hpR]
    exact_mod_cast hp.one_lt
  · have hp2 : 2 < p := by
      have := hp.two_le
      by_contra hnot
      have heq : p = 2 := by omega
      exact h (heq ▸ hparity heq)
    rw [div_lt_one hpR]
    exact_mod_cast hp2

end Problem337

end

end OAI

-- Upstream module OAI.NumberTheory.EgyptianFractions.ResidueIntervalCount

namespace OAI
noncomputable section
open scoped BigOperators

namespace Problem337

/-- The exact number of natural numbers below `N` in one residue class. -/
theorem card_range_zmod_eq {d : ℕ} [NeZero d] (N : ℕ) (r : ZMod d) :
    ((Finset.range N).filter (fun n : ℕ => (n : ZMod d) = r)).card =
      N / d + if r.val < N % d then 1 else 0 := by
  have hd : 0 < d := NeZero.pos d
  have he : (Finset.range N).filter (fun n : ℕ => (n : ZMod d) = r) =
      (Finset.range N).filter (fun n => Nat.ModEq d n r.val) := by
    apply Finset.filter_congr
    intro n hn
    simpa only [ZMod.natCast_zmod_val] using
      (ZMod.natCast_eq_natCast_iff n r.val d)
  rw [he, ← Nat.count_eq_card_filter_range,
    Nat.count_modEq_card N hd r.val, Nat.mod_eq_of_lt r.val_lt]

/-- Exact quotient/remainder decomposition for any collection of residues. -/
theorem card_range_zmod_mem {d : ℕ} [NeZero d] (N : ℕ) (S : Finset (ZMod d)) :
    ((Finset.range N).filter (fun n : ℕ => (n : ZMod d) ∈ S)).card =
      (N / d) * S.card + (S.filter (fun r => r.val < N % d)).card := by
  classical
  rw [← Finset.sum_card_fiberwise_eq_card_filter (Finset.range N) S
    (fun n : ℕ => (n : ZMod d))]
  simp_rw [card_range_zmod_eq]
  rw [Finset.sum_add_distrib]
  simp [mul_comm]

end Problem337

end

end OAI

-- Upstream module OAI.NumberTheory.EgyptianFractions.PeriodicResidueCount

namespace OAI
noncomputable section

namespace Problem337

/-- A periodic predicate has one full period's worth of solutions in each block. -/
theorem periodic_count_mul {p : ℕ → Prop} [DecidablePred p] {d : ℕ}
    (hp : Function.Periodic p d) (q : ℕ) :
    Nat.count p (q * d) = q * Nat.count p d := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, Nat.count_add']
    have hshift : (fun k => p (k + d)) = p := by
      funext k
      exact hp k
    simp only [hshift, ih]
    ring

/-- Exact quotient-and-remainder formula for a periodic counting function. -/
theorem periodic_count_div_mod {p : ℕ → Prop} [DecidablePred p] {d : ℕ}
    (hp : Function.Periodic p d) (N : ℕ) :
    Nat.count p N = (N / d) * Nat.count p d + Nat.count p (N % d) := by
  conv_lhs => rw [← Nat.mod_add_div N d]
  rw [Nat.count_add']
  have hshift : (fun k => p (k + d * (N / d))) = p := by
    funext k
    simpa [Nat.mul_comm] using hp.nsmul (N / d) k
  simp only [hshift]
  rw [Nat.mul_comm d, periodic_count_mul hp]
  omega

/-- The count on an initial interval differs from its periodic mean by at most the number
of allowed residues in one period. This bound is uniform in the length of the interval. -/
theorem periodic_count_discrepancy {p : ℕ → Prop} [DecidablePred p] {d : ℕ}
    (hd : 0 < d) (hp : Function.Periodic p d) (N : ℕ) :
    |(Nat.count p N : ℝ) - (N : ℝ) * Nat.count p d / d| ≤ Nat.count p d := by
  have hcount := periodic_count_div_mod hp N
  have hrem := Nat.count_monotone p (Nat.mod_lt N hd).le
  have hdiv := Nat.mod_add_div N d
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hremR : (Nat.count p (N % d) : ℝ) ≤ Nat.count p d := by exact_mod_cast hrem
  have hmodR : ((N % d : ℕ) : ℝ) ≤ d := by exact_mod_cast (Nat.mod_lt N hd).le
  have hdivR : ((N % d : ℕ) : ℝ) + (d : ℝ) * (N / d : ℕ) = N := by exact_mod_cast hdiv
  have hcountR : (Nat.count p N : ℝ) =
      (N / d : ℕ) * (Nat.count p d : ℝ) + Nat.count p (N % d) := by exact_mod_cast hcount
  have hnonneg : (0 : ℝ) ≤ Nat.count p d := by positivity
  have hterm0 : 0 ≤ ((N % d : ℕ) : ℝ) * Nat.count p d / d := by positivity
  have hterm : ((N % d : ℕ) : ℝ) * Nat.count p d / d ≤ Nat.count p d := by
    apply (div_le_iff₀ hdR).2
    nlinarith [mul_le_mul_of_nonneg_right hmodR hnonneg]
  have heq : (Nat.count p N : ℝ) - (N : ℝ) * Nat.count p d / d =
      Nat.count p (N % d) - ((N % d : ℕ) : ℝ) * Nat.count p d / d := by
    rw [hcountR, ← hdivR]
    field_simp
    ring
  rw [heq, abs_le]
  constructor <;> linarith [show (0 : ℝ) ≤ Nat.count p (N % d) by positivity]

/-- Shifting a periodic predicate does not change its mass over a full period. -/
theorem periodic_count_shift_period {p : ℕ → Prop} [DecidablePred p] {d : ℕ}
    (hp : Function.Periodic p d) (a : ℕ) :
    Nat.count (fun n => p (a + n)) d = Nat.count p d := by
  have h₁ := Nat.count_add p a d
  have h₂ := Nat.count_add' p a d
  have hshift : (fun n => p (n + d)) = p := funext hp
  simp only [hshift] at h₂
  omega

/-- Counting a predicate on a shifted natural interval is the same as counting
its translate on an initial interval. -/
theorem filter_Ico_card_eq_count_shift (p : ℕ → Prop) [DecidablePred p]
    (a N : ℕ) :
    ((Finset.Ico a (a + N)).filter p).card =
      Nat.count (fun n => p (a + n)) N := by
  rw [Nat.count_eq_card_filter_range, ← Nat.Ico_zero_eq_range]
  have hmap := Finset.map_add_left_Ico 0 N a
  rw [Nat.add_zero] at hmap
  rw [← hmap, Finset.filter_map, Finset.card_map]
  rfl

/-- Sharp periodic discrepancy on any shifted interval: the error is bounded
by one period's mass, independent of both endpoints. -/
theorem periodic_Ico_count_discrepancy {p : ℕ → Prop} [DecidablePred p] {d : ℕ}
    (hd : 0 < d) (hp : Function.Periodic p d) (a N : ℕ) :
    |(((Finset.Ico a (a + N)).filter p).card : ℝ) -
      (N : ℝ) * Nat.count p d / d| ≤ Nat.count p d := by
  have hshift : Function.Periodic (fun n => p (a + n)) d := by
    intro n
    simpa only [Nat.add_assoc] using hp (a + n)
  have h := periodic_count_discrepancy hd hshift N
  rw [periodic_count_shift_period hp a] at h
  simpa only [filter_Ico_card_eq_count_shift] using h

/-- The periodic mass of a predicate on residue classes is its finite cardinality. -/
theorem zmod_predicate_period_count (d : ℕ) [NeZero d]
    (P : ZMod d → Prop) [DecidablePred P] :
    Nat.count (fun n : ℕ => P (n : ZMod d)) d =
      (Finset.univ.filter P).card := by
  classical
  simpa [Nat.count_eq_card_filter_range, Nat.div_self (NeZero.pos d)] using
    (card_range_zmod_mem d (Finset.univ.filter P))

/-- Residue classes are equidistributed up to one copy of the allowed set on
any natural interval, without a primality or coprimality assumption. -/
theorem zmod_predicate_Ico_discrepancy (d : ℕ) [NeZero d]
    (P : ZMod d → Prop) [DecidablePred P] (a N : ℕ) :
    |(((Finset.Ico a (a + N)).filter (fun n : ℕ => P (n : ZMod d))).card : ℝ) -
      (N : ℝ) * (Finset.univ.filter P).card / d| ≤ (Finset.univ.filter P).card := by
  have hp : Function.Periodic (fun n : ℕ => P (n : ZMod d)) d := by
    intro n
    simp
  have h := periodic_Ico_count_discrepancy (NeZero.pos d) hp a N
  simpa only [zmod_predicate_period_count d P] using h

end Problem337

end

end OAI

-- Upstream module OAI.NumberTheory.EgyptianFractions.GoldbachSieveRemainder

namespace OAI
/-!
The exact finite progression error for the binary Goldbach polynomial. No
prime-distribution estimate or sieve-density lower bound is assumed here.
-/

noncomputable section

namespace Problem337

/-- The local root-count definition is the cardinality of the corresponding
finite set whenever the modulus is nonzero. -/
theorem goldbachSieveRootCount_eq_filter_card (u d : ℕ) [NeZero d] :
    goldbachSieveRootCount u d =
      (Finset.univ.filter (fun x : ZMod d => x * ((u : ZMod d) - x) = 0)).card := by
  classical
  unfold goldbachSieveRootCount GoldbachSieveRoot
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- On the natural interval used for ordered positive prime pairs, the
truncated natural subtraction agrees with subtraction in the residue ring. -/
theorem goldbach_polynomial_dvd_iff_zmod (u d n : ℕ) (hn : n ≤ u) :
    d ∣ n * (u - n) ↔
      (n : ZMod d) * ((u : ZMod d) - (n : ZMod d)) = 0 := by
  rw [← Nat.cast_sub hn, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]

end Problem337

end

end OAI

-- Upstream module OAI.NumberTheory.EgyptianFractions.PrimePairSieveModel

namespace OAI
noncomputable section
open scoped BigOperators

namespace Problem337.PrimePairSieve

/-- Pushing a finite set through a noninjective map retains the multiplicity
of each image value. In particular, the two ordered Goldbach pairs with
coordinates exchanged must not be identified by the polynomial map. -/
def fiberWeight (A : Finset ℕ) (f : ℕ → ℕ) (y : ℕ) : ℝ :=
  ((A.filter (fun x => f x = y)).card : ℝ)

lemma fiberWeight_nonneg (A : Finset ℕ) (f : ℕ → ℕ) (y : ℕ) :
    0 ≤ fiberWeight A f y := by
  exact Nat.cast_nonneg _

lemma sum_fiberWeight_indicator (A : Finset ℕ) (f : ℕ → ℕ)
    (p : ℕ → Prop) [DecidablePred p] :
    (∑ y ∈ A.image f, if p y then fiberWeight A f y else 0) =
      ((A.filter (fun x => p (f x))).card : ℝ) := by
  classical
  rw [← Finset.sum_filter]
  unfold fiberWeight
  rw [← Nat.cast_sum]
  congr 1
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  congr 1
  ext x
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hx, _, hp⟩
    exact ⟨hx, hp⟩
  · rintro ⟨hx, hp⟩
    exact ⟨hx, Finset.mem_image_of_mem f hx, hp⟩

/-- A concrete `BoundingSieve` attached to any polynomial image, with exact
fiber weights rather than an unjustified injectivity assumption. -/
def imageSieve (A : Finset ℕ) (f : ℕ → ℕ) (P : ℕ)
    (hP : Squarefree P) (ν : ArithmeticFunction ℝ)
    (hν : ν.IsMultiplicative)
    (hνpos : ∀ p : ℕ, p.Prime → p ∣ P → 0 < ν p)
    (hνlt : ∀ p : ℕ, p.Prime → p ∣ P → ν p < 1) : BoundingSieve where
  support := A.image f
  prodPrimes := P
  prodPrimes_squarefree := hP
  weights := fiberWeight A f
  weights_nonneg := fiberWeight_nonneg A f
  totalMass := A.card
  nu := ν
  nu_mult := hν
  nu_pos_of_prime := hνpos
  nu_lt_one_of_prime := hνlt

lemma imageSieve_multSum (A : Finset ℕ) (f : ℕ → ℕ) (P : ℕ)
    (hP : Squarefree P) (ν : ArithmeticFunction ℝ)
    (hν : ν.IsMultiplicative)
    (hνpos : ∀ p : ℕ, p.Prime → p ∣ P → 0 < ν p)
    (hνlt : ∀ p : ℕ, p.Prime → p ∣ P → ν p < 1) (d : ℕ) :
    (imageSieve A f P hP ν hν hνpos hνlt).multSum d =
      ((A.filter (fun x => d ∣ f x)).card : ℝ) := by
  exact sum_fiberWeight_indicator A f (fun y => d ∣ y)

lemma imageSieve_siftedSum (A : Finset ℕ) (f : ℕ → ℕ) (P : ℕ)
    (hP : Squarefree P) (ν : ArithmeticFunction ℝ)
    (hν : ν.IsMultiplicative)
    (hνpos : ∀ p : ℕ, p.Prime → p ∣ P → 0 < ν p)
    (hνlt : ∀ p : ℕ, p.Prime → p ∣ P → ν p < 1) :
    (imageSieve A f P hP ν hν hνpos hνlt).siftedSum =
      ((A.filter (fun x => P.Coprime (f x))).card : ℝ) := by
  exact sum_fiberWeight_indicator A f (fun y => P.Coprime y)

lemma imageSieve_rem (A : Finset ℕ) (f : ℕ → ℕ) (P : ℕ)
    (hP : Squarefree P) (ν : ArithmeticFunction ℝ)
    (hν : ν.IsMultiplicative)
    (hνpos : ∀ p : ℕ, p.Prime → p ∣ P → 0 < ν p)
    (hνlt : ∀ p : ℕ, p.Prime → p ∣ P → ν p < 1) (d : ℕ) :
    (imageSieve A f P hP ν hν hνpos hνlt).rem d =
      ((A.filter (fun x => d ∣ f x)).card : ℝ) - ν d * A.card := by
  rw [BoundingSieve.rem, imageSieve_multSum]
  rfl

end Problem337.PrimePairSieve

end

end OAI
namespace OAI
noncomputable section

open scoped BigOperators

namespace Problem337

instance goldbachSieveRootFintype (u d : ℕ) [NeZero d] :
    Fintype (GoldbachSieveRoot u d) :=
  inferInstanceAs (Fintype {x : ZMod d // x * ((u : ZMod d) - x) = 0})

instance goldbachSieveRootNonempty (u d : ℕ) : Nonempty (GoldbachSieveRoot u d) :=
  ⟨⟨0, by simp⟩⟩

/-- Reduction modulo two possibly noncoprime moduli is injective when the
source modulus is their least common multiple. This remains true on roots. -/
def goldbachSieveRootLCMEmbedding (u a b : ℕ) :
    GoldbachSieveRoot u (a.lcm b) ↪
      GoldbachSieveRoot u a × GoldbachSieveRoot u b := by
  let e : ZMod (a.lcm b) →+* ZMod a × ZMod b :=
    ZMod.castHom (dvd_refl (a.lcm b)) _
  have einj : Function.Injective e := ZMod.castHom_injective _
  have he (x : GoldbachSieveRoot u (a.lcm b)) :
      (e x.val).1 * ((u : ZMod a) - (e x.val).1) = 0 ∧
        (e x.val).2 * ((u : ZMod b) - (e x.val).2) = 0 := by
    have h := congrArg e x.property
    simpa only [map_mul, map_sub, map_natCast, map_zero, Prod.mul_def,
      Prod.sub_def, Prod.ext_iff, Prod.fst_natCast, Prod.snd_natCast,
      Prod.fst_zero, Prod.snd_zero] using h
  refine ⟨fun x => (⟨(e x.val).1, (he x).1⟩, ⟨(e x.val).2, (he x).2⟩), ?_⟩
  intro x y hxy
  apply Subtype.ext
  apply einj
  apply Prod.ext
  · exact congrArg (fun z : GoldbachSieveRoot u a × GoldbachSieveRoot u b => z.1.val) hxy
  · exact congrArg (fun z : GoldbachSieveRoot u a × GoldbachSieveRoot u b => z.2.val) hxy

/-- LCM-submultiplicativity of the root count. This needs no squarefreeness. -/
theorem goldbachSieveRootCount_lcm_le (u a b : ℕ) [NeZero a] [NeZero b] :
    goldbachSieveRootCount u (a.lcm b) ≤
      goldbachSieveRootCount u a * goldbachSieveRootCount u b := by
  unfold goldbachSieveRootCount
  rw [← Nat.card_prod]
  exact Nat.card_le_card_of_injective (goldbachSieveRootLCMEmbedding u a b)
    (goldbachSieveRootLCMEmbedding u a b).injective

/-- Zero is always a root, so each positive modulus has positive local count. -/
theorem goldbachSieveRootCount_eq_two_pow (u d : ℕ) (hd : Squarefree d) :
    goldbachSieveRootCount u d =
      2 ^ (d.primeFactors.filter (fun p => ¬p ∣ u)).card := by
  rw [goldbachSieveRootCount_squarefree u d hd]
  have hf : (∏ p ∈ d.primeFactors, if p ∣ u then 1 else 2) =
      ∏ p ∈ d.primeFactors.filter (fun p => ¬p ∣ u), (2 : ℕ) := by
    rw [Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro p hp
    split_ifs <;> simp_all
  rw [hf, Finset.prod_const]

/-- Squarefree local root counts are bounded by the number of subsets of
prime factors, uniformly in the target. -/
theorem goldbachSieveRootCount_le_two_pow (u d : ℕ) (hd : Squarefree d) :
    goldbachSieveRootCount u d ≤ 2 ^ d.primeFactors.card := by
  rw [goldbachSieveRootCount_eq_two_pow u d hd]
  exact Nat.pow_le_pow_right (by omega) (Finset.card_filter_le _ _)

end Problem337

end

end OAI

-- Upstream module OAI.NumberTheory.EgyptianFractions.GoldbachSelbergBound

namespace OAI
noncomputable section
open scoped BigOperators
open Finset

namespace Problem337.GoldbachSelberg

/-- The actual multiplicity-preserving sieve for an even target. -/
def sieve (N P : ℕ) (hN : 2 ∣ N) (hP : Squarefree P) : BoundingSieve :=
  PrimePairSieve.imageSieve (Icc 1 (N - 1)) (fun x => x * (N - x)) P hP
    (goldbachSieveDensity N) (goldbachSieveDensity_isMultiplicative N)
    (fun p hp _ => goldbachSieveDensity_prime_pos N p hp)
    (fun p hp _ => goldbachSieveDensity_prime_lt_one N p hp (fun _ => hN))

/-- A concrete finite denominator, independent of proof-valued sieve parameters. -/
def denominator (N P z : ℕ) : ℝ :=
  ∑ d ∈ P.divisors, if d ≤ z then
    goldbachSieveDensity N d *
      ∏ p ∈ d.primeFactors, (1 - goldbachSieveDensity N p)⁻¹ else 0

theorem normalizer_eq_denominator (N P z : ℕ) (hN : 2 ∣ N) (hP : Squarefree P) :
    SelbergOptimal.normalizer (sieve N P hN hP) z = denominator N P z := by
  unfold SelbergOptimal.normalizer denominator
  apply sum_congr rfl
  intro d hd
  rw [BoundingSieve.selbergTerms_apply]
  rfl

theorem denominator_pos (N P : ℕ) (hN : 2 ∣ N) (hP : Squarefree P)
    {z : ℕ} (hz : 1 ≤ z) : 0 < denominator N P z := by
  rw [← normalizer_eq_denominator N P z hN hP]
  exact SelbergOptimal.normalizer_pos _ hz

end Problem337.GoldbachSelberg

end

end OAI

-- Upstream module OAI.NumberTheory.EgyptianFractions.SmoothRankin

namespace OAI
noncomputable section

open scoped BigOperators

namespace Problem337

/-- A finite nonnegative sum over smooth numbers is bounded by the finite
Euler product. Only the local prime-power series need to be summable. -/
theorem smooth_sum_le_euler_product
    (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (hf1 : f 1 = 1)
    (hmul : ∀ {m n}, Nat.Coprime m n → f (m * n) = f m * f n)
    (hsum : ∀ {p : ℕ}, p.Prime → Summable (fun j : ℕ => ‖f (p ^ j)‖))
    (N : ℕ) (s : Finset ℕ) (hs : ∀ n ∈ s, n ∈ N.smoothNumbers) :
    (∑ n ∈ s, f n) ≤ ∏ p ∈ N.primesBelow, ∑' j : ℕ, f (p ^ j) := by
  classical
  obtain ⟨_, hprod⟩ := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    hf1 hmul hsum N
  calc
    (∑ n ∈ s, f n) = ∑ n ∈ s.subtype (fun n => n ∈ N.smoothNumbers), f n :=
      (Finset.sum_subtype_of_mem f hs).symm
    _ ≤ ∑' n : N.smoothNumbers, f n :=
      hprod.summable.sum_le_tsum _ (fun n _ => hf n)
    _ = ∏ p ∈ N.primesBelow, ∑' j : ℕ, f (p ^ j) := hprod.tsum_eq

end Problem337

end

end OAI


open Finset

namespace CentralSelberg

theorem prime_log_mass (m : ℕ) (hm : 0 < m) :
    (∑ p ∈ m.primeFactors, Real.log (p:ℝ)) ≤ Real.log m := by
  rw [← Real.log_prod (fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)]
  rw [← Nat.cast_prod]
  apply Real.log_le_log
  · exact_mod_cast Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  · exact_mod_cast Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)

/-- An elementary upper bound for the weighted prime harmonic sum via counting multiples. -/
theorem weighted_harmonic (y : ℕ) (hy : 1 ≤ y) :
    (∑ p ∈ y.primesLE, Real.log (p:ℝ)/(p:ℝ)) ≤ 2*Real.log y := by
  let T := Finset.Ioc 0 y
  have hcnt (p : ℕ) : ((T.filter (p ∣ ·)).card:ℝ) = (y/p:ℕ) := by
    exact_mod_cast Nat.Ioc_filter_dvd_card_eq_div y p
  have hsum : (∑ p ∈ y.primesLE, ((y/p:ℕ):ℝ)*Real.log p) ≤ (y:ℝ)*Real.log y := by
    calc
      _ = ∑ p ∈ y.primesLE, ∑ k ∈ T, if p ∣ k then Real.log p else 0 := by
        refine sum_congr rfl fun p _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcnt]
      _ = ∑ k ∈ T, ∑ p ∈ y.primesLE, if p ∣ k then Real.log p else 0 := Finset.sum_comm
      _ ≤ ∑ _k ∈ T, Real.log y := by
        refine sum_le_sum fun k hk => ?_
        obtain ⟨hkpos, hky⟩ := Finset.mem_Ioc.mp hk
        rw [← Finset.sum_filter]
        have heq : (y.primesLE.filter (· ∣ k)) = k.primeFactors := by
          ext p
          simp only [Finset.mem_filter, Nat.mem_primesLE, Nat.mem_primeFactors]
          exact ⟨fun h => ⟨h.1.2, h.2, hkpos.ne'⟩, fun h => ⟨⟨(Nat.le_of_dvd hkpos h.2.1).trans hky, h.1⟩, h.2.1⟩⟩
        rw [heq]
        exact (prime_log_mass _ hkpos).trans (Real.log_le_log (by exact_mod_cast hkpos) (by exact_mod_cast hky))
      _ = _ := by simp [T]
  have hyR : (0:ℝ) < y := by exact_mod_cast hy
  apply (le_of_mul_le_mul_left (a := (y:ℝ)) ?_ hyR)
  calc
    _ = ∑ p ∈ y.primesLE, (y:ℝ)*(Real.log p/p) := Finset.mul_sum ..
    _ ≤ ∑ p ∈ y.primesLE, 2*(((y/p:ℕ):ℝ)*Real.log p) := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hpy,hprime⟩ := Nat.mem_primesLE.mp hp
      have hp0 : (0:ℝ) < p := by exact_mod_cast hprime.pos
      have hd : 1 ≤ y/p := (Nat.le_div_iff_mul_le hprime.pos).mpr (by simpa)
      have hdiv : y ≤ 2*((y/p)*p) := by
        have he := Nat.div_add_mod y p
        have hr := Nat.mod_lt y hprime.pos
        have hpq := Nat.mul_le_mul_right p hd
        rw [Nat.mul_comm p] at he
        omega
      have hr : (y:ℝ) ≤ 2*(((y/p:ℕ):ℝ)*p) := by exact_mod_cast hdiv
      rw [← mul_div_assoc, div_le_iff₀ hp0]
      calc
        _ ≤ (2*(((y/p:ℕ):ℝ)*p))*Real.log p :=
          mul_le_mul_of_nonneg_right hr (Real.log_nonneg (by exact_mod_cast hprime.one_le))
        _ = _ := by ring
    _ ≤ _ := by rw [← Finset.mul_sum]; linarith

end CentralSelberg


open Finset
namespace CentralSelberg

/-- First logarithmic moment of a finite Euler product. -/
theorem powerset_moment (s : Finset ℕ) (g l : ℕ → ℝ)
    (hg : ∀ i ∈ s, 0 ≤ g i) :
    (∑ t ∈ s.powerset, (∏ i ∈ t, g i)*(∑ i ∈ t, l i)) =
      (∏ i ∈ s, (1+g i)) * (∑ i ∈ s, g i/(1+g i)*l i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hn : 1+g a ≠ 0 := by have := hg a (Finset.mem_insert_self ..); linarith
    have hi := ih (fun p hp => hg p (mem_insert_of_mem hp))
    rw [Finset.sum_powerset_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    have hexp : (∑ t ∈ s.powerset, (∏ i ∈ insert a t, g i)*(∑ i ∈ insert a t, l i)) =
        g a*l a * (∏ i ∈ s, (1+g i)) +
        g a * (∑ t ∈ s.powerset, (∏ i ∈ t, g i)*(∑ i ∈ t, l i)) := by
      rw [Finset.prod_one_add s, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t ht => ?_
      have hat : a ∉ t := fun h => ha ((Finset.mem_powerset.mp ht) h)
      rw [Finset.prod_insert hat, Finset.sum_insert hat]
      ring
    rw [hexp, hi]
    field_simp
    ring

end CentralSelberg


open Finset
open OAI.Problem337
namespace CentralSelberg
noncomputable section

def rho (n p : ℕ) := goldbachSieveDensity n p

def wgt (n p : ℕ) : ℝ := rho n p * (1-rho n p)⁻¹

theorem rho_bounds (n : ℕ) (hn : 2∣n) (p : ℕ) (hp : p.Prime) :
    0 < rho n p ∧ rho n p < 1 :=
  ⟨goldbachSieveDensity_prime_pos n p hp, goldbachSieveDensity_prime_lt_one n p hp (fun _ => hn)⟩

theorem wgt_pos (n : ℕ) (hn : 2∣n) (p : ℕ) (hp : p.Prime) : 0 < wgt n p := by
  have h := rho_bounds n hn p hp
  exact mul_pos h.1 (inv_pos.mpr (by linarith [h.2]))

theorem wgt_ratio (n : ℕ) (hn : 2∣n) (p : ℕ) (hp : p.Prime) :
    wgt n p/(1+wgt n p) = rho n p := by
  have h := (rho_bounds n hn p hp).2
  have hpos := wgt_pos n hn p hp
  unfold wgt at *
  field_simp
  ring

theorem harmonic_product (y : ℕ) :
    Real.log ((y:ℝ)+1) ≤ ∏ p ∈ y.primesLE, (1-(p:ℝ)⁻¹)⁻¹ := by
  let S := Finset.Icc 1 y
  have hsm (k : ℕ) (hk : k ∈ S) : k ∈ (y+1).smoothNumbers :=
    Nat.mem_smoothNumbers_of_lt (Finset.mem_Icc.mp hk).1 (by have := (Finset.mem_Icc.mp hk).2; omega)
  have hratio (p : ℕ) (hp : p.Prime) : (p : ℝ)⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have hsum := smooth_sum_le_euler_product (fun k => (k : ℝ)⁻¹)
    (fun k => inv_nonneg.mpr (Nat.cast_nonneg k)) (by simp)
    (fun {_ _} _ => by simp [Nat.cast_mul, mul_inv_rev, mul_comm])
    (fun {p} hp => by
      have hp0 : 0 ≤ (p : ℝ)⁻¹ := by positivity
      simp_rw [Nat.cast_pow, ← inv_pow]
      simpa only [Real.norm_eq_abs, abs_pow, abs_of_nonneg hp0] using
        summable_geometric_of_lt_one (by positivity) (hratio p hp))
    (y + 1) S hsm
  have hgeo (p : ℕ) (hp : p ∈ y.primesLE) :
      (∑' j : ℕ, (((p ^ j : ℕ) : ℝ))⁻¹) = (1 - (p : ℝ)⁻¹)⁻¹ := by
    simp_rw [Nat.cast_pow, ← inv_pow]
    exact tsum_geometric_of_lt_one (by positivity) (hratio p (Nat.prime_of_mem_primesLE hp))
  calc
    _ ≤ (harmonic y:ℝ) := by simpa using log_add_one_le_harmonic y
    _ = ∑ k ∈ S, (k:ℝ)⁻¹ := by
      rw [harmonic_eq_sum_Icc]
      push_cast
      rfl
    _ ≤ _ := hsum.trans_eq (Finset.prod_congr rfl hgeo)

end
end CentralSelberg
open Finset OAI.Problem337
namespace CentralSelberg
noncomputable section

def mass (n y : ℕ) : ℝ := ∏ p ∈ y.primesLE, (1+wgt n p)
def index (t : Finset ℕ) : ℕ := ∏ p ∈ t, p
def weight (n : ℕ) (t : Finset ℕ) : ℝ := ∏ p ∈ t, wgt n p

theorem denominator_as_sum (n y z : ℕ) :
    GoldbachSelberg.denominator n (primorial y) z =
      ∑ t ∈ y.primesLE.powerset, if index t ≤ z then weight n t else 0 := by
  classical
  let P := primorial y
  have prime (t : Finset ℕ) (ht : t∈y.primesLE.powerset) : ∀ p∈t, p.Prime :=
    fun p hp => Nat.prime_of_mem_primesLE ((Finset.mem_powerset.mp ht) hp)
  have hfac (t : Finset ℕ) (ht : t∈y.primesLE.powerset) :
      (index t).primeFactors=t := Nat.primeFactors_prod (prime t ht)
  have hmap : P.divisors = y.primesLE.powerset.image index := by
    ext d
    constructor
    · intro hd
      have hsq := (squarefree_primorial y).squarefree_of_dvd (Nat.dvd_of_mem_divisors hd)
      have hmono := Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) (primorial_ne_zero y)
      rw [primeFactors_primorial] at hmono
      exact Finset.mem_image.mpr ⟨d.primeFactors, Finset.mem_powerset.mpr hmono, Nat.prod_primeFactors_of_squarefree hsq⟩
    · rintro hd
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hd
      exact Nat.mem_divisors.mpr ⟨Finset.prod_dvd_prod_of_subset _ _ _ (Finset.mem_powerset.mp ht),primorial_ne_zero y⟩
  unfold GoldbachSelberg.denominator
  change (∑ d ∈ P.divisors, _) = _
  rw [hmap, Finset.sum_image (fun a ha b hb hh => (hfac a ha).symm.trans ((congrArg Nat.primeFactors hh).trans (hfac b hb)))]
  refine Finset.sum_congr rfl fun t ht => ?_
  split_ifs
  · rw [hfac t ht, index, (goldbachSieveDensity_isMultiplicative n).map_prod_of_prime t (prime t ht)]
    exact (Finset.prod_mul_distrib).symm
  · rfl

theorem retained (n y : ℕ) (hn : 2∣n) (hy : 2≤y) :
    mass n y ≤ 2 * GoldbachSelberg.denominator n (primorial y) (y^8) := by
  let T := y.primesLE.powerset
  let W := weight n
  let D := GoldbachSelberg.denominator n (primorial y) (y^8)
  have wp (t : Finset ℕ) (ht : t ∈ T) : 0 ≤ W t :=
    Finset.prod_nonneg fun p hp => (wgt_pos n hn p (Nat.prime_of_mem_primesLE ((Finset.mem_powerset.mp ht) hp))).le
  have total : (∑ t ∈ T, W t) = mass n y := (Finset.prod_one_add _).symm
  have heavy_point (t : Finset ℕ) (ht : t ∈ T) :
      (if y^8 < index t then W t else 0)*(8*Real.log y) ≤ W t*Real.log (index t) := by
    have hip : 0 < index t := Finset.prod_pos fun p hp =>
      (Nat.prime_of_mem_primesLE ((Finset.mem_powerset.mp ht) hp)).pos
    split
    · rename_i hl
      apply mul_le_mul_of_nonneg_left _ (wp t ht)
      have hlog := Real.log_le_log (show (0:ℝ) < ((y^8:ℕ):ℝ) by positivity) (show ((y^8:ℕ):ℝ) ≤ index t by exact_mod_cast hl.le)
      simpa only [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] using hlog
    · rw [zero_mul]
      exact mul_nonneg (wp t ht) (Real.log_nonneg (by exact_mod_cast hip))
  have mean := powerset_moment y.primesLE (wgt n) (fun p => Real.log (p:ℝ))
    (fun p hp => (wgt_pos n hn p (Nat.prime_of_mem_primesLE hp)).le)
  have hsumlog (t : Finset ℕ) (ht : t∈T) :
      Real.log (index t) = ∑ p ∈ t, Real.log (p:ℝ) := by
    unfold index
    rw [Nat.cast_prod, Real.log_prod]
    intro p hp; exact_mod_cast (Nat.prime_of_mem_primesLE ((Finset.mem_powerset.mp ht) hp)).ne_zero
  have bound : (∑ p ∈ y.primesLE, wgt n p/(1+wgt n p)*Real.log p) ≤ 4*Real.log y := by
    calc
      _ ≤ ∑ p ∈ y.primesLE, 2*(Real.log p/p) := by
        refine sum_le_sum fun p hp => ?_
        have hpP := Nat.prime_of_mem_primesLE hp
        have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpP.one_le)
        rw [wgt_ratio n hn p hpP]
        unfold rho
        rw [goldbachSieveDensity_prime n p hpP]
        split <;> ring_nf <;> first | rfl | nlinarith [mul_nonneg hlog (inv_nonneg.mpr (Nat.cast_nonneg p : (0:ℝ) ≤ _))]
      _ ≤ _ := by rw [←Finset.mul_sum]; linarith [weighted_harmonic y (by omega)]
  have hmass : 0 ≤ mass n y := Finset.prod_nonneg (fun p hp => by
    linarith [wgt_pos n hn p (Nat.prime_of_mem_primesLE hp)])
  have moment : (∑ t ∈ T, W t*Real.log (index t)) ≤ mass n y * (4*Real.log y) := by
    calc
      _ = ∑ t ∈ y.primesLE.powerset, (∏ p ∈ t, wgt n p)*(∑ p ∈ t, Real.log p) :=
        sum_congr rfl (fun t ht => by rw [hsumlog t ht]; rfl)
      _ = _ := mean
      _ ≤ _ := mul_le_mul_of_nonneg_left bound hmass
  have hdiff : (∑ t ∈ T, if y^8 < index t then W t else 0) = mass n y - D := by
    rw [← total, show D = _ from denominator_as_sum n y (y^8), ← Finset.sum_sub_distrib]
    apply sum_congr rfl; intro t _; by_cases h : index t ≤ y^8 <;> simp [h,not_lt.mpr,lt_of_not_ge,W]
  have hh := (sum_le_sum heavy_point).trans moment
  rw [← Finset.sum_mul, hdiff] at hh
  have hl : 0 < Real.log y := Real.log_pos (by exact_mod_cast (show 1<y by omega))
  change mass n y ≤ 2*D
  apply (le_of_mul_le_mul_right (a := Real.log y) ?_ hl)
  linarith only [hh]

end
end CentralSelberg


open Filter Topology
namespace CentralSelberg

/-- A small prime cutoff with enough logarithmic length for the denominator. -/
theorem scales :
    ∀ᶠ n : ℕ in atTop, ∃ y : ℕ, 2≤y ∧
       Real.log (n:ℝ) ≤ 32*Real.log ((y:ℝ)+1) ∧
       (((y^8:ℕ):ℝ)^2*(1+Real.log (y^8:ℕ))^4 + 2*(y:ℝ)) * (Real.log n)^2 ≤ 18*n := by
  have hs := (isLittleO_log_rpow_rpow_atTop (6:ℝ) (by norm_num : (0:ℝ)<1/2)).bound (by norm_num : (0:ℝ)<1)
  have hs' := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hs
  have hl := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1
  filter_upwards [hs',hl,eventually_ge_atTop (2^32:ℕ)] with n hn hlog hn32
  change 1 ≤ Real.log (n:ℝ) at hlog
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hn1 : 1 ≤ (n:ℝ) := by linarith [show (2:ℝ)^32 ≤ n by exact_mod_cast hn32]
  have hbig : (Real.log n)^6 ≤ Real.sqrt n := by
    have hr : (n:ℝ)^(1/2:ℝ) = Real.sqrt n := (Real.sqrt_eq_rpow _).symm
    simpa only [Real.norm_eq_abs, Real.rpow_natCast_mul, Real.rpow_ofNat, abs_of_nonneg (by positivity : 0≤(Real.log n)^6),
      abs_of_nonneg (Real.rpow_nonneg hn0.le _), one_mul, hr, abs_of_nonneg (Real.sqrt_nonneg _)] using hn
  let u : ℝ := (n:ℝ)^(1/32:ℝ)
  let y := ⌊u⌋₊
  have hu : 0≤u := Real.rpow_nonneg hn0.le _
  have hu32 : u^32 = n := by
    rw [show u^32 = (n:ℝ)^((1/32:ℝ)*32) from (Real.rpow_mul_natCast hn0.le _ _).symm]
    norm_num
  have hy2 : 2≤y := by
    apply (Nat.le_floor_iff hu).mpr
    by_contra! h
    have hp := pow_lt_pow_left₀ h hu (by decide : 32≠0)
    rw [hu32] at hp
    exact (not_lt_of_ge (show (2:ℝ)^32 ≤ n by exact_mod_cast hn32)) hp
  have hyp : (0:ℝ)<y := by exact_mod_cast (show 0<y by omega)
  have hyr : (1:ℝ)≤y := by exact_mod_cast (show 1≤y by omega)
  have hlow := pow_le_pow_left₀ hyp.le (Nat.floor_le hu : (y:ℝ) ≤ u) 32
  have hhigh := pow_le_pow_left₀ hu (Nat.lt_floor_add_one u).le 32
  rw [hu32] at hlow hhigh
  have hylog : Real.log (n:ℝ) ≤ 32*Real.log ((y:ℝ)+1) := by
    have hh := Real.log_le_log hn0 hhigh
    simpa only [Real.log_pow, Nat.cast_ofNat, y] using hh
  have hy16 : (y:ℝ)^16 ≤ Real.sqrt n := by
    apply (Real.le_sqrt (by positivity) hn0.le).mpr
    convert hlow using 1; ring
  have hy1 : (y:ℝ) ≤ Real.sqrt n := by
    exact (le_self_pow₀ hyr (by decide : 16≠0)).trans hy16
  have hly : Real.log ((y^8:ℕ):ℝ) ≤ Real.log n := by
    apply Real.log_le_log (by positivity)
    rw [Nat.cast_pow]
    exact (pow_le_pow_right₀ hyr (by decide : 8≤32)).trans hlow
  have hp4 : (1+Real.log ((y^8:ℕ):ℝ))^4 ≤ (2*Real.log n)^4 :=
    pow_le_pow_left₀ (by have := Real.log_nonneg (show (1:ℝ)≤(y^8:ℕ) by exact_mod_cast (Nat.one_le_pow _ _ (by omega : 1≤y))); linarith) (by linarith) _
  rw [Nat.cast_pow] at hp4
  have hsqr := Real.sq_sqrt hn0.le
  have hmain : Real.sqrt n*(Real.log n)^6 ≤ n := by nlinarith [mul_le_mul_of_nonneg_left hbig (Real.sqrt_nonneg n)]
  have hminor : Real.sqrt n*(Real.log n)^2 ≤ n :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlog (by decide : 2≤6)) (Real.sqrt_nonneg n)).trans hmain
  refine ⟨y,hy2,hylog,?_⟩
  rw [Nat.cast_pow]
  calc
    _ ≤ (Real.sqrt n*(2*Real.log n)^4 + 2*Real.sqrt n)*(Real.log n)^2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      apply add_le_add _ (by linarith only [hy1])
      apply mul_le_mul (by convert hy16 using 1; ring) hp4 (by positivity) (Real.sqrt_nonneg n)
    _ ≤ _ := by linarith only [hmain,hminor]

end CentralSelberg

open Finset Filter OAI.Problem337
namespace CentralSelberg

noncomputable section

def localFactor (p : ℕ) : ℝ := (1 - (p : ℝ)⁻¹)⁻¹

lemma one_le_localFactor (p : ℕ) (hp : p.Prime) : 1 ≤ localFactor p := by
  have h : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hi := inv_lt_one_of_one_lt₀ h
  unfold localFactor
  rw [← one_div, le_div_iff₀ (sub_pos.mpr hi), one_mul]
  linarith [show 0 ≤ (p : ℝ)⁻¹ by positivity]

lemma totientRatio_eq_prod (n : ℕ) (hn : 0 < n) :
    (n : ℝ) / (n.totient : ℝ) = ∏ p ∈ n.primeFactors, localFactor p := by
  have ht : (n.totient : ℝ) = (n : ℝ) * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
    simpa using congrArg (fun q : ℚ => (q : ℝ)) (Nat.totient_eq_mul_prod_factors n)
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [ht, div_mul_eq_div_div, div_self hn', one_div, ← Finset.prod_inv_distrib]
  rfl

lemma one_le_totientRatio (n : ℕ) (hn : 0 < n) :
    1 ≤ (n : ℝ) / (n.totient : ℝ) := by
  rw [totientRatio_eq_prod n hn]
  exact one_le_prod₀ fun p hp => one_le_localFactor p (Nat.prime_of_mem_primeFactors hp)

lemma euler_mass_totient (n y : ℕ) (hn : 2 ∣ n) (hnp : 0 < n) :
    Real.log ((y : ℝ) + 1) ^ 2 ≤ ((n : ℝ) / n.totient) * mass n y := by
  let T := y.primesLE
  let corr := fun p : ℕ => if p ∣ n then localFactor p else 1
  have hloc (p : ℕ) (hp : p ∈ T) :
      localFactor p ^ 2 ≤ corr p * (1 + wgt n p) := by
    have hpP := Nat.prime_of_mem_primesLE hp
    have h1 : (1 : ℝ) < p := by exact_mod_cast hpP.one_lt
    have hp0 : (0 : ℝ) < p := by linarith
    have hr := rho_bounds n hn p hpP
    have hw : 1 + wgt n p = (1 - rho n p)⁻¹ := by
      unfold wgt
      have hne : 1 - rho n p ≠ 0 := by linarith [hr.2]
      field_simp [hne]
      ring
    rw [hw]
    have hdens : rho n p = if p ∣ n then 1 / (p : ℝ) else 2 / (p : ℝ) :=
      goldbachSieveDensity_prime n p hpP
    by_cases hd : p ∣ n
    · rw [hdens, ite_eq_left hd, one_div, show corr p = localFactor p by simp [corr, hd]]
      exact le_of_eq (pow_two _)
    · rw [hdens, ite_eq_right hd, show corr p = 1 by simp [corr, hd], one_mul]
      have ha : 0 < 1 - (p : ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ h1)
      have hb : 0 < 1 - 2 / (p : ℝ) := by rw [hdens, ite_eq_right hd] at hr; linarith [hr.2]
      unfold localFactor
      rw [inv_pow]
      exact (inv_le_inv₀ (sq_pos_of_pos ha) hb).2 (by
        rw [div_eq_mul_inv]
        nlinarith only [sq_nonneg ((p : ℝ)⁻¹)])
  have hc : (∏ p ∈ T, corr p) ≤ (n : ℝ) / n.totient := by
    change (∏ p ∈ T, if p ∣ n then localFactor p else 1) ≤ _
    rw [← Finset.prod_filter, totientRatio_eq_prod n hnp]
    have hsub : T.filter (· ∣ n) ⊆ n.primeFactors := by
      intro p hp
      obtain ⟨hpT, hd⟩ := mem_filter.mp hp
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primesLE hpT, hd, hnp.ne'⟩
    exact prod_le_prod_of_subset_of_one_le₀ hsub
      (fun p hp => (zero_le_one.trans (one_le_localFactor p
        (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1))))
      (fun p hp _ => one_le_localFactor p (Nat.prime_of_mem_primeFactors hp))
  have hm : 0 ≤ mass n y := prod_nonneg fun p hp => by
    linarith [wgt_pos n hn p (Nat.prime_of_mem_primesLE hp)]
  calc
    _ ≤ (∏ p ∈ T, localFactor p) ^ 2 :=
      pow_le_pow_left₀ (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) y]))
        (harmonic_product y) _
    _ = ∏ p ∈ T, localFactor p ^ 2 := (Finset.prod_pow ..).symm
    _ ≤ ∏ p ∈ T, corr p * (1 + wgt n p) := prod_le_prod₀ (fun _ _ => sq_nonneg _) hloc
    _ = (∏ p ∈ T, corr p) * mass n y := Finset.prod_mul_distrib
    _ ≤ _ := mul_le_mul_of_nonneg_right hc hm

end
end CentralSelberg

open Finset OAI.Problem337
noncomputable section

/-- Either both primes survive the sieve, or one belongs to the sieving primes. -/

private theorem sifted (m A H y : ℕ) (hm : 2 ∣ m) (hy : 2 ≤ y) (hb : A+H ≤ m) :
    (((Ico A (A+H)).filter (fun p => (primorial y).Coprime (p * (m-p)))).card : ℝ) ≤
      (H : ℝ) / GoldbachSelberg.denominator m (primorial y) (y ^ 8) +
        ((((y ^ 8 : ℕ) : ℝ) ^ 2 * (1 + Real.log ((y ^ 8 : ℕ) : ℝ)) ^ 4) + 2 * (y : ℝ)) := by
  classical
  let P := primorial y
  let z := y ^ 8
  let D := GoldbachSelberg.denominator m P z
  have hz : 1 ≤ z := Nat.one_le_pow 8 y (by omega)
  have hP := squarefree_primorial y
  have hD : 0 < D := GoldbachSelberg.denominator_pos m P hm hP hz
  let B := A+H
  let L := B-A
  have hB : B = A + L := by unfold L B; omega
  let s := PrimePairSieve.imageSieve (Ico A B) (fun p => p * (m - p)) P hP
    (goldbachSieveDensity m) (goldbachSieveDensity_isMultiplicative m)
    (fun p hp _ => goldbachSieveDensity_prime_pos m p hp)
    (fun p hp _ => goldbachSieveDensity_prime_lt_one m p hp (fun _ => hm))
  have hrem (d : ℕ) [NeZero d] : |s.rem d| ≤ goldbachSieveRootCount m d := by
    have hfilter : (Ico A B).filter (fun p => d ∣ p * (m - p)) =
        (Ico A (A + L)).filter (fun p : ℕ =>
          (p : ZMod d) * ((m : ZMod d) - (p : ZMod d)) = 0) := by
      rw [← hB]
      apply filter_congr
      intro p hp
      exact goldbach_polynomial_dvd_iff_zmod m d p
        ((mem_Ico.mp hp).2.le.trans hb)
    dsimp only [s]
    rw [PrimePairSieve.imageSieve_rem, Nat.card_Ico, hfilter]
    have hd := zmod_predicate_Ico_discrepancy d
      (fun x : ZMod d => x * ((m : ZMod d) - x) = 0) A L
    rw [← goldbachSieveRootCount_eq_filter_card m d] at hd
    simpa only [goldbachSieveDensity_apply, div_mul_eq_mul_div, mul_comm (L : ℝ)] using hd
  have hlcm : ∀ a ∈ s.prodPrimes.divisors, ∀ b ∈ s.prodPrimes.divisors,
      |s.rem (a.lcm b)| ≤ (2 : ℝ) ^ a.primeFactors.card * (2 : ℝ) ^ b.primeFactors.card := by
    intro a ha b hb
    have haP : a ∣ P := Nat.dvd_of_mem_divisors ha
    have hbP : b ∣ P := Nat.dvd_of_mem_divisors hb
    let : NeZero a := ⟨(hP.squarefree_of_dvd haP).ne_zero⟩
    let : NeZero b := ⟨(hP.squarefree_of_dvd hbP).ne_zero⟩
    let : NeZero (a.lcm b) := ⟨(hP.squarefree_of_dvd (Nat.lcm_dvd haP hbP)).ne_zero⟩
    calc
      _ ≤ (goldbachSieveRootCount m (a.lcm b) : ℝ) := hrem _
      _ ≤ (goldbachSieveRootCount m a : ℝ) * goldbachSieveRootCount m b := by
        exact_mod_cast goldbachSieveRootCount_lcm_le m a b
      _ ≤ _ := by
        exact_mod_cast Nat.mul_le_mul
          (goldbachSieveRootCount_le_two_pow m a (hP.squarefree_of_dvd haP))
          (goldbachSieveRootCount_le_two_pow m b (hP.squarefree_of_dvd hbP))
  have hnorm : SelbergOptimal.normalizer s z = D := by
    unfold SelbergOptimal.normalizer D GoldbachSelberg.denominator
    apply sum_congr rfl
    intro d _
    rw [BoundingSieve.selbergTerms_apply]
    rfl
  have hmass : s.totalMass = (L : ℝ) := by
    change ((Ico A B).card : ℝ) = _
    rw [Nat.card_Ico]
  have hsift : s.siftedSum = (((Ico A B).filter (fun p => P.Coprime (p * (m - p)))).card : ℝ) :=
    PrimePairSieve.imageSieve_siftedSum _ _ _ _ _ _ _ _
  have hs := SelbergOptimal.siftedSum_le_log_error s hz hlcm
  rw [hnorm, hmass, hsift] at hs

  have hL : L = H := by unfold L B; omega
  rw [hL] at hs
  exact hs.trans (by dsimp only [B,z,D,P]; linarith [(Nat.cast_nonneg y : (0:ℝ) ≤ y)])

end
end FixedEvenIntervalSieve

open FixedEvenIntervalSieve Filter
namespace GN53.Switch
open Finset
set_option maxHeartbeats 1300000

def Rough (H q : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ≤ H → ¬ p ∣ q

lemma small_dvd {p y : ℕ} (hp : p.Prime) :
    p ∣ primorial y ↔ p ≤ y := by
  have hP := (squarefree_primorial y).ne_zero
  have hh := Nat.mem_primeFactors (n:=primorial y) (p:=p)
  simpa [primeFactors_primorial,Nat.mem_primesLE,hp,hP] using hh.symm

theorem linear_sieve :
    ∃ X : ℕ, 2 ≤ X ∧ ∀ N H A r n : ℕ, X ≤ N → N ≤ H →
      Rough H r → 0 < n → Even n →
      ∀ S : Finset ℕ, S ⊆ Ico A (A+H) →
      (∀ s ∈ S, r*s ≤ n ∧ Rough H s ∧ Rough H (n-r*s)) →
      (S.card:ℝ) * (Real.log (N : ℝ))^2 ≤
        8264 * ((n : ℝ) / (n.totient : ℝ)) * (H : ℝ) := by
  classical
  obtain ⟨X, hX⟩ := eventually_atTop.mp CentralSelberg.scales
  obtain ⟨Y,hY⟩ := eventually_atTop.mp
    ((Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 3)
  refine ⟨max 2 (max X Y), le_max_left _ _, ?_⟩
  intro N H A r n hN hNH hr hn he S hs hS
  have hN2 : 2 ≤ N := by omega
  have hn0 : 0 < N := by omega
  have hXH : X ≤ H := by omega
  obtain ⟨y, hy, hlog, herr⟩ := hX H hXH
  have hlogN : 0 < Real.log (N:ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hlen' : Real.sqrt (N:ℝ) ≤ (H:ℝ) := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by positivity,by exact_mod_cast hNH.trans (Nat.le_self_pow (by decide) H)⟩
  have hyH : y ≤ H := by
    have hlogH : (3:ℝ) ≤ Real.log (H:ℝ) := hY H (by omega)
    have hz : (0:ℝ) ≤ (((y^8:ℕ):ℝ)^2*(1+Real.log (y^8:ℕ))^4) := by positivity
    have hsq : 9 ≤ Real.log (H:ℝ)^2 := by nlinarith
    have hl := mul_le_mul_of_nonneg_left hsq (by positivity : (0:ℝ) ≤ 2*y)
    have hh := mul_nonneg hz (sq_nonneg (Real.log (H:ℝ)))
    exact_mod_cast (show (y:ℝ) ≤ H by linarith only [herr,hl,hh])
  let P := primorial y
  have hP : P ≠ 0 := (squarefree_primorial y).ne_zero
  have hcop : P.Coprime r :=
    Nat.coprime_of_dvd (fun p hp hd => hr p hp (((small_dvd hp).mp hd).trans hyH))
  obtain ⟨a,_,ha⟩ := Nat.exists_mul_mod_eq_of_coprime n hcop.symm hP
  let m := a + (A+H)*P
  have hb : A+H ≤ m := by
    have := Nat.le_mul_of_pos_right (A+H) (Nat.pos_of_ne_zero hP)
    unfold m
    omega
  have hmn : r*m ≡ n [MOD P] := by
    unfold m
    rw [mul_add,← mul_assoc, Nat.add_mul_modulus_modEq_iff]
    exact ha
  have hdiv (p : ℕ) (hp : p.Prime) (hpy : p ≤ y) : p ∣ m ↔ p ∣ n := by
    have hd := hmn.dvd_iff ((small_dvd hp).mpr hpy)
    simpa [hp.dvd_mul,hr p hp (hpy.trans hyH)] using hd
  have hn2 := even_iff_two_dvd.mp he
  have hm2 := (hdiv 2 Nat.prime_two hy).mpr hn2
  have heq : CentralSelberg.mass m y = CentralSelberg.mass n y := by
    apply prod_congr rfl
    intro p hp
    obtain ⟨hpy,hpr⟩ := Nat.mem_primesLE.mp hp
    unfold CentralSelberg.wgt CentralSelberg.rho
    simp only [OAI.Problem337.goldbachSieveDensity_prime m p hpr,
      OAI.Problem337.goldbachSieveDensity_prime n p hpr,hdiv p hpr hpy]
  have sub : S ⊆ (Ico A (A+H)).filter (fun s => P.Coprime (s * (m-s))) := by
    intro s h
    obtain ⟨hlo,h1,h2⟩ := hS s h
    have hsm : s ≤ m := (mem_Ico.mp (hs h)).2.le.trans hb
    refine mem_filter.mpr ⟨hs h,Nat.coprime_of_dvd ?_⟩
    intro p hp hd hd'
    have hpy := ((small_dvd hp).mp hd).trans hyH
    rcases hp.dvd_mul.mp hd' with hbad|hbad
    · exact h1 p hp hpy hbad
    · apply h2 p hp hpy
      apply (Nat.modEq_iff_dvd' hlo).mp
      exact (((Nat.modEq_iff_dvd' hsm).mpr hbad).mul_left r).trans (hmn.of_dvd hd)

  let D := OAI.Problem337.GoldbachSelberg.denominator m (primorial y) (y ^ 8)
  let R := (n : ℝ) / (n.totient : ℝ)

  have hR : 1 ≤ R := CentralSelberg.one_le_totientRatio n hn
  have hD : 0 < D :=
    OAI.Problem337.GoldbachSelberg.denominator_pos m _ hm2 (squarefree_primorial _)
      (Nat.one_le_pow 8 y (by omega))
  have hlogH : Real.log (N : ℝ) ≤ 2 * Real.log (H : ℝ) := by
    rw [Real.sqrt_eq_rpow] at hlen'
    have hh := Real.log_le_log (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < N) _) hlen'
    rw [Real.log_rpow (by positivity : (0 : ℝ) < N)] at hh
    linarith
  have hlogs : Real.log (N : ℝ) ^ 2 ≤ 4 * Real.log (H : ℝ) ^ 2 := by
    convert pow_le_pow_left₀ hlogN.le hlogH 2 using 1; ring
  have hlog64 : Real.log (N : ℝ) ≤ 64 * Real.log ((y : ℝ) + 1) := by linarith
  have hDlower : Real.log (N : ℝ) ^ 2 ≤ 8192 * R * D := by
    have hsq := pow_le_pow_left₀ hlogN.le hlog64 2
    have hEuler := CentralSelberg.euler_mass_totient n y hn2 hn
    rw [← heq] at hEuler
    have hcut : CentralSelberg.mass m y ≤ 2 * D := CentralSelberg.retained m y hm2 hy
    have hmul := mul_le_mul_of_nonneg_left hcut (show 0 ≤ R by linarith)
    change _ ≤ R * CentralSelberg.mass m y at hEuler
    nlinarith only [hsq, hEuler, hmul]
  have hmain : ((H : ℝ) / D) * Real.log (N : ℝ) ^ 2 ≤ 8192 * R * (H : ℝ) := by
    calc
      _ ≤ ((H : ℝ) / D) * (8192 * R * D) := mul_le_mul_of_nonneg_left hDlower (by positivity)
      _ = _ := by field_simp [hD.ne']
  let E := ((y ^ 8 : ℕ) : ℝ) ^ 2 * (1 + Real.log ((y ^ 8 : ℕ) : ℝ)) ^ 4 + 2 * (y : ℝ)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have herr' : E * Real.log (N : ℝ) ^ 2 ≤ 72 * (H : ℝ) := by
    calc
      _ ≤ E * (4 * Real.log (H : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hlogs hE
      _ = 4 * (E * Real.log (H : ℝ) ^ 2) := by ring
      _ ≤ _ := by change E * Real.log (H : ℝ) ^ 2 ≤ _ at herr; linarith
  have hc := (Nat.cast_le.mpr (card_le_card sub) : (S.card:ℝ) ≤ _).trans (sifted m A H y hm2 hy hb)
  change _ ≤ (H : ℝ) / D + E at hc
  have hc' := mul_le_mul_of_nonneg_right hc (sq_nonneg (Real.log (N : ℝ)))
  have hRH : (H : ℝ) ≤ R * (H : ℝ) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg H : (0 : ℝ) ≤ H)

  change _ ≤ 8264 * R * (H : ℝ)
  linarith only [hc', hmain, herr', hRH]

#print axioms linear_sieve

def roots (R U : ℕ) := (U).primesLE.filter (fun p => R < p)

lemma roots_le (R U : ℕ) :
    ((roots R U).card : ℝ) * Real.log (R:ℝ) ≤ 2 * U := by
  by_cases hr : R = 0
  · simp [hr]
  have ht := Chebyshev.theta_le_log4_mul_x (by positivity : (0:ℝ) ≤ (U:ℝ))
  rw [Chebyshev.theta_eq_sum_primesLE_log] at ht
  have hlog : Real.log 4 ≤ 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  calc
    _ = ∑ _p ∈ roots R U, Real.log R := by simp
    _ ≤ ∑ p ∈ roots R U, Real.log p := by
      apply sum_le_sum
      intro p hp
      exact Real.log_le_log (by positivity) (by exact_mod_cast (mem_filter.mp hp).2.le)
    _ ≤ ∑ p ∈ (U).primesLE, Real.log p := by
      refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_
      intro p hp _
      exact Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le)
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg U)]

lemma prime_rough {p H : ℕ} (hp : Nat.Prime p) (h : H < p) : Rough H p := by
  intro q hq hqH hd
  have := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
  omega

def Shadow (R n L W p : ℕ) : Prop :=
  L ≤ p ∧ p < L+W ∧ R < p ∧ Nat.Prime p ∧ p+2 ≤ n ∧ Rough R (n-p) ∧ ¬ Nat.Prime (n-p)

lemma root_info {R U n L W p : ℕ} (hn : n ≤ (U)^2) (h : Shadow R n L W p) :
    (n-p).minFac ∈ roots R U := by
  obtain ⟨_,_,_,_,hb,hr,hnp⟩ := h
  have hp := Nat.minFac_prime (show n-p ≠ 1 by omega)
  have hu : (n-p).minFac ≤ U := by
    have he := (Nat.minFac_sq_le_self (by omega) hnp).trans ((Nat.sub_le n p).trans hn)
    nlinarith
  exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hu,hp⟩,
    lt_of_not_ge fun h => hr _ hp h (Nat.minFac_dvd _)⟩


theorem shadow_bound :
    ∃ X : ℕ, 2 ≤ X ∧ ∀ H R U n L W : ℕ, X ≤ H → H ≤ R → W+R ≤ H*R →
      0 < n → Even n →
      ∀ T : Finset ℕ, (∀ p ∈ T, Shadow R n L W p ∧ (n-p).minFac ≤ U) →
      (T.card:ℝ) * (Real.log (H:ℝ))^2 * Real.log (R:ℝ) ≤
        16528 * ((n : ℝ) / (n.totient : ℝ)) * ((H:ℝ)*U) := by
  obtain ⟨X,hX,hc⟩ := linear_sieve
  refine ⟨X,hX,?_⟩
  intro H R U n L W hH hR hw hn he T hT
  let f := fun p => (n-p).minFac
  let B := fun r => T.filter (fun p => f p = r)
  have hm : Set.MapsTo f (↑T : Set ℕ) (↑(roots R U) : Set ℕ) :=
    fun p hp => by
      obtain ⟨⟨_,_,_,_,hb,hr,_⟩,hu⟩ := hT p hp
      have hpr := Nat.minFac_prime (show n-p ≠ 1 by omega)
      exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hu,hpr⟩,
        lt_of_not_ge fun h => hr _ hpr h (Nat.minFac_dvd _)⟩
  have hcount : T.card = ∑ r ∈ roots R U, (B r).card := card_eq_sum_card_fiberwise hm
  have hb : ∀ r ∈ roots R U, ((B r).card:ℝ) * Real.log (H:ℝ)^2 ≤
      8264 * ((n : ℝ) / (n.totient : ℝ)) * (H : ℝ) := by
    intro r hroot
    obtain ⟨hpr,hRr⟩ := mem_filter.mp hroot
    have hr := Nat.prime_of_mem_primesLE hpr
    let g := fun p => (n-p)/r
    let A := (n-(L+W))/r
    have hng : ∀ p ∈ B r, r*g p + p = n := by
      intro p hp
      obtain ⟨hp,hf⟩ := mem_filter.mp hp
      have hd : r ∣ n-p := hf ▸ Nat.minFac_dvd (n-p)
      have := (hT p hp).1.2.2.2.2.1
      unfold g
      rw [Nat.mul_div_cancel' hd]
      omega
    have hgi : Set.InjOn g (↑(B r) : Set ℕ) := by
      intro p hp q hq hpq
      have h1 := hng p hp
      rw [hpq] at h1
      have h2 := hng q hq
      omega
    rw [← card_image_of_injOn hgi]
    refine hc H H A r n hH le_rfl (prime_rough hr (by omega)) hn he _ ?_ ?_
    · intro s hs
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hs
      have h0 := hng p hp
      obtain ⟨hl,hu,_⟩ := (hT p (mem_filter.mp hp).1).1
      refine mem_Ico.mpr ⟨Nat.div_le_div_right (by omega : n-(L+W) ≤ n-p),?_⟩
      apply lt_of_mul_lt_mul_left _ (Nat.zero_le r)
      have h1 : n-(L+W) < r*(A+1) := Nat.lt_mul_div_succ _ hr.pos
      have h2 : W+r ≤ H*r := by
        have := Nat.mul_le_mul_left (H-1) hRr.le
        rw [Nat.sub_mul,Nat.sub_mul,one_mul,one_mul] at this
        omega
      rw [mul_add,mul_one] at h1
      rw [mul_add,mul_comm r H]
      omega
    · intro s hs
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hs
      have h0 := hng p hp
      obtain ⟨_,_,hRp,hpp,_,hq,_⟩ := (hT p (mem_filter.mp hp).1).1
      refine ⟨by omega,?_,?_⟩
      · intro d hd hdh hds
        apply hq d hd (hdh.trans hR)
        rw [show n-p = r*g p by omega]
        exact dvd_mul_of_dvd_right hds _
      · rw [show n-r*g p = p by omega]
        exact prime_rough hpp (by omega)
  have hr0 : 0 ≤ Real.log (R:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ R by omega))
  rw [hcount,Nat.cast_sum,sum_mul]
  refine (mul_le_mul_of_nonneg_right (sum_le_sum hb) hr0).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hm' := mul_le_mul_of_nonneg_left (roots_le R U)
    (by positivity : 0 ≤ 8264 * ((n : ℝ) / (n.totient : ℝ)) * (H : ℝ))
  linarith only [hm']

#print axioms roots_le
#print axioms shadow_bound



open CentralSelberg

lemma cardinal_max {S : Finset ℕ} (hs : ∀ p ∈ S, Nat.Prime p)
    (hS : S.Nonempty) : 2*S.card ≤ S.max' hS + 1 ∨ S.card = 1 := by
  let p := S.max' hS
  have hp := hs p (max'_mem _ _)
  have hx : ∀ q ∈ S, q ≤ p := fun q hq => le_max' _ _ hq
  by_cases he : p = 2
  · right
    have hh : S = {p} := by
      ext q
      rw [mem_singleton]
      exact ⟨fun h => by have := (hs q h).two_le; have := hx q h; omega,
        fun h => h.symm ▸ max'_mem _ _⟩
    rw [hh,card_singleton]
  left
  let f := fun q : ℕ => if q = 2 then 0 else q/2
  have hmap : ∀ q ∈ S, f q ∈ range (p/2+1) := by
    intro q hq
    have := hx q hq
    apply mem_range.mpr
    unfold f
    split <;> omega
  have hinj : Set.InjOn f (↑S : Set ℕ) := by
    intro x hx y hy h
    have h1 := (hs x hx).two_le
    have h2 := (hs y hy).two_le
    unfold f at h
    by_cases h3 : x = 2
    · split_ifs at h <;> omega
    by_cases h4 : y = 2
    · simp [h3,h4] at h
      omega
    obtain ⟨a,ha⟩ := (hs x hx).odd_of_ne_two h3
    obtain ⟨b,hb⟩ := (hs y hy).odd_of_ne_two h4
    simp [h3,h4] at h
    omega
  have hq := card_le_card_of_injOn f hmap hinj
  rw [card_range] at hq
  obtain ⟨a,ha⟩ := hp.odd_of_ne_two he
  change 2*S.card ≤ p+1
  omega

lemma ratio_aux (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p) (hS : S.Nonempty) :
    (∏ p ∈ S, localFactor p)^2 ≤ 4*(2*(S.card:ℝ)-1) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    let p := S.max' hS
    have hps : p ∈ S := max'_mem _ _
    have hp := hs p hps
    have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
    have h1 : (0:ℝ) < p-1 := by linarith
    have h0 : (0:ℝ) < p := by linarith
    have hf : localFactor p = (p:ℝ)/(p-1) := by
      rw [localFactor,show 1-(p:ℝ)⁻¹=((p:ℝ)-1)/p by field_simp,inv_div]
    rw [← mul_prod_erase S _ hps,mul_pow,hf]
    by_cases he : S.card = 1
    · rw [he,show S.erase p = ∅ by
        apply card_eq_zero.mp
        rw [card_erase_of_mem hps,he]]
      simp only [prod_empty,Nat.cast_one,one_pow,mul_one]
      have hle : (p:ℝ)/(p-1) ≤ 2 := (div_le_iff₀ h1).mpr (by linarith)
      convert pow_le_pow_left₀ (by positivity) hle 2 using 1
      norm_num
    have h3 : 2 ≤ S.card := by have := card_pos.mpr hS; omega
    have h4 : 2*S.card ≤ p+1 := (cardinal_max hs hS).resolve_right he
    have h5 : (3:ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
    have ht : (2:ℝ)*(S.card:ℝ) ≤ p+1 := by exact_mod_cast h4
    have h6 := ih (S.erase p) (erase_ssubset hps)
      (fun q hq => hs q (mem_of_mem_erase hq)) (card_pos.mp (by rw [card_erase_of_mem hps]; omega))
    rw [card_erase_of_mem hps,Nat.cast_sub (by omega : 1 ≤ S.card),Nat.cast_one] at h6
    refine (mul_le_mul_of_nonneg_left h6 (sq_nonneg _)).trans ?_
    have h8 := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 4*(p:ℝ))
    field_simp
    nlinarith only [h8,show (2:ℝ) ≤ S.card by exact_mod_cast h3]

lemma ratio_block {n k : ℕ} (hn : 2^k ≤ n) (hu : n < 2*2^k) (hk : 1 ≤ k) :
    ((n:ℝ)/n.totient)^2 ≤ 8 * ((k:ℝ)+1) := by
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hn1 : 1 < n := lt_of_lt_of_le (one_lt_pow₀ (by decide) (by omega)) hn
  have hc : 2^n.primeFactors.card ≤ n := by
    calc
      _ = ∏ _p ∈ n.primeFactors, (2:ℕ) := by simp
      _ ≤ ∏ p ∈ n.primeFactors, p := prod_le_prod (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
      _ ≤ _ := Nat.le_of_dvd hn0 (Nat.prod_primeFactors_dvd n)
  have he : n.primeFactors.card ≤ k+1 := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [pow_succ']
    exact hc.trans (by omega)
  rw [totientRatio_eq_prod n hn0]
  refine (ratio_aux _ (fun _ hp => Nat.prime_of_mem_primeFactors hp)
    ⟨n.minFac,Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega),Nat.minFac_dvd _,hn0.ne'⟩⟩).trans ?_
  linarith [show (n.primeFactors.card:ℝ) ≤ k+1 by exact_mod_cast he]
#print axioms ratio_block



open CentralSelberg

lemma weighted_factors {k n : ℕ} (hk : 2 ≤ k) (hn : 0 < n) (hu : n < 2*2^k) :
    (∑ p ∈ n.primeFactors, Real.log p / (p:ℝ)) ≤ 4*Real.log k := by
  let S := n.primeFactors
  let A := S.filter (fun p => p ≤ k)
  let B := S.filter (fun p => ¬ p ≤ k)
  have h0 : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hl : Real.log 2 ≤ Real.log k := Real.log_le_log (by norm_num) (by exact_mod_cast hk)
  have h1 : (∑ p ∈ A, Real.log p / (p:ℝ)) ≤ 2*Real.log k := by
    refine le_trans ?_ (weighted_harmonic k (by omega))
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨hp,hpk⟩ := mem_filter.mp hp
      exact Nat.mem_primesLE.mpr ⟨hpk,Nat.prime_of_mem_primeFactors hp⟩
    · intro p hp _
      exact div_nonneg (Real.log_nonneg
        (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le)) (by positivity)
  have h2 : (∑ p ∈ B, Real.log p / (p:ℝ)) ≤ 2*Real.log k := by
    have hp : ∀ p ∈ S, Nat.Prime p := fun _ hp => Nat.prime_of_mem_primeFactors hp
    have hlog : ∑ p ∈ S, Real.log p ≤ Real.log n := by
      have hprod : 0 < ∏ p ∈ S, p := prod_pos (fun p h => (hp p h).pos)
      have h := Real.log_le_log (by exact_mod_cast hprod : (0:ℝ) < ((∏ p ∈ S,p : ℕ):ℝ))
        (by exact_mod_cast Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n) :
          ((∏ p ∈ S,p : ℕ):ℝ) ≤ n)
      rw [Nat.cast_prod,Real.log_prod (fun p h => by exact_mod_cast (hp p h).ne_zero)] at h
      exact h
    have hnk := Real.log_le_log (by positivity : (0:ℝ) < n)
      (by exact_mod_cast (hu.le.trans_eq (pow_succ' 2 k).symm) : (n:ℝ) ≤ 2^(k+1))
    rw [Real.log_pow,Nat.cast_add,Nat.cast_one] at hnk
    calc
      _ ≤ ∑ p ∈ B, Real.log p / (k:ℝ) := by
        apply sum_le_sum
        intro p h
        obtain ⟨h,hpk⟩ := mem_filter.mp h
        exact div_le_div_of_nonneg_left (Real.log_nonneg (by exact_mod_cast (hp p h).one_le))
          h0 (by exact_mod_cast (show k ≤ p by omega))
      _ = (∑ p ∈ B, Real.log p) / (k:ℝ) := (sum_div _ _ _).symm
      _ ≤ _ := by
        rw [div_le_iff₀ h0]
        refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun p h _ => Real.log_nonneg (by exact_mod_cast (hp p h).one_le))) ?_
        refine hlog.trans (hnk.trans ?_)
        rw [mul_comm (2*Real.log k)]
        nlinarith [Real.log_two_gt_d9,show (2:ℝ) ≤ k by exact_mod_cast hk]
  have he := sum_filter_add_sum_filter_not S (fun p => p ≤ k) (fun p => Real.log p/(p:ℝ))
  change ∑ p ∈ S, Real.log p/(p:ℝ) ≤ _
  rw [← he]
  change (∑ p ∈ A, Real.log p / (p:ℝ)) + (∑ p ∈ B, Real.log p / (p:ℝ)) ≤ _
  linarith


lemma square_mass {k n : ℕ} (hk : 2 ≤ k) (hn : 0 < n) (hu : n < 2*2^k) :
    (∏ p ∈ n.primeFactors, (1+(p:ℝ)⁻¹)) ≤ 2*(1+8*Real.log (k:ℝ)) := by
  classical
  have hk0 : 0 < k := by omega
  let S := n.primeFactors
  let T := S.powerset
  let W := fun t : Finset ℕ => ∏ p ∈ t, (p:ℝ)⁻¹
  let M := ∏ p ∈ S, (1+(p:ℝ)⁻¹)
  have hp : ∀ p ∈ S, Nat.Prime p := fun _ h => Nat.prime_of_mem_primeFactors h
  have hip : ∀ t ∈ T, 0 < index t :=
    fun t ht => prod_pos (fun p h => (hp _ (mem_powerset.mp ht h)).pos)
  have wp : ∀ t, 0 ≤ W t := fun t => prod_nonneg (fun _ _ => by positivity)
  have hsum : (∑ t ∈ T, W t) = M := (prod_one_add _).symm
  have hm : 0 ≤ M := prod_nonneg (fun _ _ => by positivity)
  have hmean : ∑ t ∈ T, W t * Real.log (index t) ≤ M * (4*Real.log k) := by
    have hf : (∑ p ∈ S, (p:ℝ)⁻¹/(1+(p:ℝ)⁻¹)*Real.log p) ≤ 4*Real.log k := by
      refine le_trans ?_ (weighted_factors hk hn hu)
      apply sum_le_sum
      intro p h
      have hl := Real.log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast (hp p h).one_le)
      rw [div_eq_mul_inv (Real.log p),mul_comm (Real.log p)]
      exact mul_le_mul_of_nonneg_right (div_le_self (by positivity)
        (le_add_of_nonneg_right (by positivity))) hl
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hf hm)
    unfold M
    rw [← powerset_moment S (fun p => (p:ℝ)⁻¹) (fun p => Real.log p)
      (fun _ _ => by positivity)]
    apply le_of_eq
    apply sum_congr rfl
    intro t ht
    unfold index W
    rw [Nat.cast_prod,Real.log_prod (fun p h => by exact_mod_cast (hp p (mem_powerset.mp ht h)).ne_zero)]
  let A := T.filter (fun t => index t ≤ k^8)
  let B := T.filter (fun t => ¬index t ≤ k^8)
  have hA : ∑ t ∈ A, W t ≤ 1+8*Real.log k := by
    have hinj : Set.InjOn index (↑A : Set (Finset ℕ)) := by
      have hf : ∀ t ∈ A, (index t).primeFactors = t :=
        fun t ht => Nat.primeFactors_prod (fun _ h => hp _ (mem_powerset.mp (mem_filter.mp ht).1 h))
      intro a ha b hb h
      exact (hf a ha).symm.trans ((congrArg Nat.primeFactors h).trans (hf b hb))
    have hsub : A.image index ⊆ Icc 1 (k^8) := by
      intro x hx
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
      exact mem_Icc.mpr ⟨hip t (mem_filter.mp ht).1,(mem_filter.mp ht).2⟩
    calc
      _ = ∑ d ∈ A.image index, (d:ℝ)⁻¹ := by
        rw [sum_image hinj]
        simp [W,index,prod_inv_distrib]
      _ ≤ ∑ d ∈ Icc 1 (k^8), (d:ℝ)⁻¹ :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ _ := by
        have h := harmonic_le_one_add_log (k^8)
        simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,
          Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] using h
  have hB : (∑ t ∈ B, W t) * (8*Real.log k) ≤ M*(4*Real.log k) := by
    rw [sum_mul]
    refine le_trans ?_ hmean
    calc
      _ ≤ ∑ t ∈ B, W t * Real.log (index t) := by
        apply sum_le_sum
        intro t ht
        refine mul_le_mul_of_nonneg_left ?_ (wp t)
        have h := Real.log_le_log (by positivity : (0:ℝ) < (k:ℝ)^8)
          (by exact_mod_cast (lt_of_not_ge (mem_filter.mp ht).2).le : (k:ℝ)^8 ≤ index t)
        simpa only [Real.log_pow,Nat.cast_ofNat] using h
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun t ht _ => mul_nonneg (wp t) (Real.log_nonneg (by exact_mod_cast hip t ht)))
  have htotal : ∑ t ∈ A, W t + ∑ t ∈ B, W t = M :=
    (sum_filter_add_sum_filter_not T _ W).trans hsum
  have hl := Real.log_pos (show (1:ℝ) < k by exact_mod_cast (show 1 < k by omega))
  change M ≤ _
  have hb : 2*(∑ t ∈ B, W t) ≤ M := by
    apply le_of_mul_le_mul_right _ hl
    linarith only [hB]
  linarith only [hA,hb,htotal]


noncomputable def adjust (p : ℕ) : ℝ := (p:ℝ)^2 / ((p:ℝ)^2-1)

lemma telescoping (m : ℕ) (hm : 1 ≤ m) :
    ∏ p ∈ Icc 2 m, adjust p = 2*(m:ℝ)/(m+1) := by
  induction m,hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [prod_Icc_succ_top (by omega),ih,adjust]
    push_cast
    have hp : (0:ℝ) < m := by exact_mod_cast hm
    have h1 : (0:ℝ) < ((m:ℝ)+1)^2-1 := by nlinarith
    field_simp
    ring

lemma adjust_le {n : ℕ} (hn : 0 < n) : ∏ p ∈ n.primeFactors, adjust p ≤ 2 := by
  have h : ∀ p ∈ Icc 2 n, 1 ≤ adjust p := by
    intro p hp
    have h2 : (2:ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp hp).1
    unfold adjust
    rw [le_div_iff₀ (by nlinarith : (0:ℝ) < (p:ℝ)^2-1)]
    linarith
  have hs : n.primeFactors ⊆ Icc 2 n := by
    intro p hp
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hp
    exact mem_Icc.mpr ⟨hpr.two_le,Nat.le_of_dvd hn hd⟩
  refine (prod_le_prod_of_subset_of_one_le₀ hs
    (fun p hp => le_trans zero_le_one (h p (hs hp))) (fun p hp _ => h p hp)).trans ?_
  rw [telescoping n hn,div_le_iff₀ (by positivity : (0:ℝ) < n+1)]
  linarith

theorem ratio_log {k n : ℕ} (hk : 2 ≤ k) (hn : 0 < n) (hu : n < 2*2^k) :
    (n:ℝ)/n.totient ≤ 4*(1+8*Real.log k) := by
  have hfac : ∀ p ∈ n.primeFactors, localFactor p = adjust p * (1+(p:ℝ)⁻¹) := by
    intro p hp
    have h2 : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have h0 : (0:ℝ) < p := by linarith
    have h1 : (0:ℝ) < p-1 := by linarith
    have h3 : (0:ℝ) < (p:ℝ)^2-1 := by nlinarith
    rw [localFactor,show 1-(p:ℝ)⁻¹=((p:ℝ)-1)/p by field_simp,inv_div,adjust]
    field_simp
    ring
  rw [totientRatio_eq_prod n hn,prod_congr rfl hfac,prod_mul_distrib]
  exact (mul_le_mul (adjust_le hn) (square_mass hk hn hu)
    (prod_nonneg (fun _ _ => by positivity)) (by norm_num)).trans_eq (by ring)
#print axioms ratio_log


end GN53.Switch
end
namespace GN53
open Finset
set_option maxHeartbeats 1000000

def Safe (n k d : ℕ) (p : ℕ → ℕ) : Prop :=
  ∀ c : ℕ → ℤ, (∀ i < d, |c i| ≤ 2) → (∃ i < d, c i ≠ 0) →
    ∀ z : ℤ, (k:ℤ) ≤ |(∑ i ∈ range d, c i * p i) + n*z|

def digit (a : ℕ) : ℤ := if a = 0 then 0 else if a = 1 then 1 else -1
def value (n p a : ℕ) := if a = 0 then 0 else if a = 1 then p else n-p

def code (n d : ℕ) (p f : ℕ → ℕ) :=
  (∑ i ∈ range d, value n (p i) (f i)) % n

lemma code_congr {n d : ℕ} {p : ℕ → ℕ} (hb : ∀ i < d, p i ≤ n) (f : ℕ → ℕ) :
    (∑ i ∈ range d, digit (f i) * p i) ≡ (code n d p f : ℤ) [ZMOD (n:ℤ)] := by
  have hh : (∑ i ∈ range d, digit (f i) * p i) ≡
      (∑ i ∈ range d, (value n (p i) (f i) : ℤ)) [ZMOD (n:ℤ)] := by
    apply Int.ModEq.sum
    intro i hi
    have h := hb _ (mem_range.mp hi)
    unfold digit value
    split_ifs <;> simp [Int.modEq_iff_dvd, Nat.cast_sub h]
  apply hh.trans
  rw [← Nat.cast_sum, Int.natCast_modEq_iff]
  exact (Nat.mod_modEq _ _).symm

lemma circle {a b n k : ℕ} {s : ℤ}
    (hc : s ≡ (a:ℤ)-b [ZMOD (n:ℤ)]) (hs : ∀ z : ℤ, (k:ℤ) ≤ |s+n*z|) :
    k ≤ Nat.dist a b ∧ Nat.dist a b + k ≤ n ∨ n < Nat.dist a b := by
  obtain ⟨z,hz⟩ := Int.modEq_iff_dvd.mp hc
  have h0 := hs z
  have h1 := hs (z+1)
  have h2 := hs (z-1)
  rw [mul_add, mul_one] at h1
  rw [mul_sub, mul_one] at h2
  simp only [abs_eq_max_neg] at h0 h1 h2
  rcases le_total a b with h | h
  · rw [Nat.dist_eq_sub_of_le h]
    omega
  · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le h]
    omega

theorem bridge {n k d : ℕ} {p : ℕ → ℕ} (hn : 0 < n)
    (hb : ∀ i < d, p i ≤ n) (hs : Safe n k d p)
    (f g : ℕ → ℕ) (hfg : ∀ i < d, f i < 3 ∧ g i < 3) (hne : ∃ i < d, f i ≠ g i) :
    k ≤ Nat.dist (code n d p f) (code n d p g) ∧
      Nat.dist (code n d p f) (code n d p g) + k ≤ n := by
  let c := fun i => digit (f i) - digit (g i)
  have hc : ∀ i < d, |c i| ≤ 2 := by
    intro i _
    unfold c digit
    split_ifs <;> norm_num
  have he : ∃ i < d, c i ≠ 0 := by
    obtain ⟨i,hi,he⟩ := hne
    refine ⟨i,hi,?_⟩
    have h := hfg i hi
    unfold c digit
    split_ifs <;> omega
  have hcon := (code_congr hb f).sub (code_congr hb g)
  rw [← sum_sub_distrib] at hcon
  simp only [← sub_mul] at hcon
  refine (circle hcon (hs c hc he)).resolve_right ?_
  have ha : code n d p f < n := Nat.mod_lt _ hn
  have hb' : code n d p g < n := Nat.mod_lt _ hn
  rcases le_total (code n d p f) (code n d p g) with h | h
  · rw [Nat.dist_eq_sub_of_le h]
    omega
  · rw [Nat.dist_comm,Nat.dist_eq_sub_of_le h]
    omega

end GN53


namespace GN53
open Finset
def pairs (k n : ℕ) : Finset ℕ :=
  (range (2^k/2)).filter fun x => 5 ≤ x ∧ Nat.Prime x ∧ Nat.Prime (n-x)

def target (k n : ℕ) : Prop :=
  let N : ℕ := 2^k
  let d := k/3
  ∃ p : ℕ → ℕ, (∀ i < d, 5 ≤ p i ∧ p i < N/2 ∧ Nat.Prime (p i) ∧ Nat.Prime (n-p i)) ∧
    let C := fun f : ℕ → ℕ => (∑ i ∈ Finset.range d,
      if f i = 0 then 0 else if f i = 1 then p i else n-p i) % n
    ∀ f g : ℕ → ℕ, (∀ i < d, f i < 3 ∧ g i < 3) → (∃ i < d, f i ≠ g i) →
      k ≤ Nat.dist (C f) (C g) ∧ Nat.dist (C f) (C g) + k ≤ n


end GN53

namespace GN53
open Finset
def Affine (p : ℕ → ℕ) (d : ℕ) : Prop :=
  ∀ c : ℕ → ℤ, (∀ i < d, |c i| ≤ 2) → (∑ i ∈ range d, c i) = 0 →
    (∑ i ∈ range d, c i * p i) = 0 → ∀ i < d, c i = 0

lemma branch {A : Finset ℕ} (ha : 1 < A.card) :
    ∃ q : ℕ, 0 < q ∧ (∀ x ∈ A, ∀ y ∈ A, x % q = y % q) ∧
      ∃ x ∈ A, ∃ y ∈ A, x % (q*3) ≠ y % (q*3) := by
  classical
  let P := fun j : ℕ => ∃ x ∈ A, ∃ y ∈ A, x % (3^j) ≠ y % (3^j)
  have hp : ∃ j, P j := by
    obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp ha
    have h : x+y < 3^(x+y) := Nat.lt_pow_self (by decide)
    refine ⟨x+y,x,hx,y,hy,?_⟩
    rwa [Nat.mod_eq_of_lt (show x < 3^(x+y) by omega),
         Nat.mod_eq_of_lt (show y < 3^(x+y) by omega)]
  have h := Nat.find_spec hp
  have h0 : Nat.find hp ≠ 0 := by
    intro he
    rw [he] at h
    obtain ⟨x,_,y,_,hne⟩ := h
    rw [pow_zero] at hne
    omega
  let j := Nat.find hp - 1
  refine ⟨3^j, by positivity, ?_, ?_⟩
  · intro x hx y hy
    by_contra hn
    exact Nat.find_min hp (show j < Nat.find hp by unfold j; omega) ⟨x,hx,y,hy,hn⟩
  · rw [← pow_succ, show j+1 = Nat.find hp by unfold j; omega]
    exact h

lemma cancel_digit {q x a : ℕ} {t : ℤ} (hq : 0 < q)
    (h : x % q = a % q) (hn : x % (q*3) ≠ a % (q*3))
    (ht : |t| ≤ 2) (hd : ((q*3:ℕ):ℤ) ∣ t * ((x:ℤ)-a)) : t = 0 := by
  have hq' : (q:ℤ) ≠ 0 := by omega
  have hsmall : (q:ℤ) ∣ (x:ℤ)-a := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr h.symm)
  have hbig : ¬ ((q*3:ℕ):ℤ) ∣ (x:ℤ)-a := by
    intro h'
    exact hn (Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr h')).symm
  obtain ⟨r,hr⟩ := hsmall
  rw [hr] at hd hbig
  push_cast at hd hbig
  have hr3 : ¬ 3 ∣ r := by
    intro h3
    exact hbig (mul_dvd_mul_left _ h3)
  rw [mul_left_comm] at hd
  have h3 : (3:ℤ) ∣ t*r := (mul_dvd_mul_iff_left hq').mp hd
  have ht3 := ((show Prime (3:ℤ) by norm_num).dvd_or_dvd h3).resolve_right hr3
  rw [abs_le] at ht
  omega

lemma extend {q d x a : ℕ} {p : ℕ → ℕ} (hq : 0 < q)
    (h : x % q = a % q) (hn : x % (q*3) ≠ a % (q*3))
    (hp : ∀ i < d, p i % (q*3) = a % (q*3)) (hi : Affine p d) :
    Affine (Function.update p d x) (d+1) := by
  intro c hc hs hw
  rw [sum_range_succ] at hs hw
  rw [Function.update_self] at hw
  have he : (∑ i ∈ range d, c i * (Function.update p d x i : ℤ)) =
      ∑ i ∈ range d, c i * p i := by
    refine sum_congr rfl fun i hi' => ?_
    rw [Function.update_of_ne (mem_range.mp hi').ne]
  rw [he] at hw
  have hd : ((q*3:ℕ):ℤ) ∣ ∑ i ∈ range d, c i * ((p i:ℤ)-a) := by
    refine dvd_sum fun i hi' => dvd_mul_of_dvd_right ?_ _
    exact Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr (hp i (mem_range.mp hi')).symm)
  have heq : ∑ i ∈ range d, c i * ((p i:ℤ)-a) = -(c d * ((x:ℤ)-a)) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul]
    rw [show ∑ i ∈ range d, c i = -c d by omega,
        show ∑ i ∈ range d, c i * p i = -(c d * (x:ℤ)) by omega]
    ring
  rw [heq, dvd_neg] at hd
  have hz := cancel_digit hq h hn (hc d (by omega)) hd
  simp only [hz, zero_mul, add_zero] at hs hw
  intro i hi'
  by_cases hid : i = d
  · rwa [hid]
  · exact hi c (fun j hj => hc j (by omega)) hs hw i (by omega)

theorem tree (t : ℕ) (A : Finset ℕ) (ha : 3^t < A.card) :
    ∃ p : ℕ → ℕ, (∀ i < t+2, p i ∈ A) ∧ Affine p (t+2) := by
  classical
  induction t generalizing A with
  | zero =>
    obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp ha
    refine ⟨fun i => if i = 0 then x else y, ?_, ?_⟩
    · intro i _
      dsimp only
      split <;> assumption
    · intro c _ hs hw i hi
      simp [sum_range_succ] at hs hw
      have hzero : c 1 = 0 := by
        have hxy : (y:ℤ)-x ≠ 0 := by omega
        apply (mul_eq_zero.mp (show c 1 * ((y:ℤ)-x) = 0 by
          rw [show c 0 = -c 1 by omega] at hw
          linarith)).resolve_right hxy
      interval_cases i <;> omega
  | succ t ih =>
    have h1 : 1 < A.card := lt_of_le_of_lt (Nat.one_le_pow _ _ (by decide)) ha
    obtain ⟨q,hq,hall,x,hx,y,hy,hne⟩ := branch h1
    let f := fun u : ℕ => u/q%3
    have hmap : ∀ u ∈ A, f u ∈ range 3 := fun _ _ => mem_range.mpr (Nat.mod_lt _ (by decide))
    obtain ⟨b,_,hb⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (n := 3^t) hmap (by rw [card_range, mul_comm, ← pow_succ]; exact ha)
    obtain ⟨p,hp,hi⟩ := ih _ hb
    have h0 := hp 0 (by omega)
    have ha0 := (mem_filter.mp h0).1
    have he : ∀ i < t+2, p i % (q*3) = p 0 % (q*3) := by
      intro i h
      obtain ⟨hm,he'⟩ := mem_filter.mp (hp i h)
      rw [Nat.mod_mul, Nat.mod_mul (x:=p 0), hall _ hm _ ha0]
      change p 0 % q + q * f (p i) = p 0 % q + q * f (p 0)
      rw [he', (mem_filter.mp h0).2]
    have hout : ∃ u ∈ A, u % (q*3) ≠ p 0 % (q*3) := by
      by_cases he' : x % (q*3) = p 0 % (q*3)
      · exact ⟨y,hy,fun h => hne (he'.trans h.symm)⟩
      · exact ⟨x,hx,he'⟩
    obtain ⟨u,hu,hout'⟩ := hout
    refine ⟨Function.update p (t+2) u, ?_, extend hq (hall _ hu _ ha0) hout' he hi⟩
    intro i hi'
    by_cases h : i = t+2
    · simpa [h] using hu
    · rw [Function.update_of_ne h]
      exact (mem_filter.mp (hp i (by omega))).1

end GN53

namespace GN53.Radial
open Finset
open scoped Classical
set_option maxHeartbeats 1500000

def shift (x y : ℕ) : ℤ := (y:ℤ)-x
lemma magnitude (x y : ℕ) : |shift x y| = (Nat.dist x y:ℤ) := by
  unfold shift
  rw [abs_eq_max_neg]
  rcases le_total x y with h|h
  · rw [Nat.dist_eq_sub_of_le h]; omega
  · rw [Nat.dist_comm,Nat.dist_eq_sub_of_le h]; omega

def Raw (k n x t b : ℕ) (p : ℕ → ℕ) : Prop :=
  (∀ i < t, p i ∈ pairs k n) ∧
  2*(∑ i ∈ range t, Nat.dist x (p i))+k ≤ b ∧
  ∀ c : ℕ → ℤ, (∀ i < t, |c i| ≤ 2) → (∃ i < t, c i ≠ 0) →
    (k:ℤ) ≤ |∑ i ∈ range t, c i * shift x (p i)|

def Path (k n x t b : ℕ) : Prop := ∃ p, Raw k n x t b p

lemma bound {k n x t b : ℕ} {p : ℕ → ℕ} (h : Raw k n x t b p) {c : ℕ → ℤ}
    (hc : ∀ i < t, |c i| ≤ 2) :
    |∑ i ∈ range t, c i * shift x (p i)| + k ≤ (b:ℤ) := by
  have he : |∑ i ∈ range t, c i * shift x (p i)| ≤
      2*(∑ i ∈ range t, (Nat.dist x (p i):ℤ)) := by
    rw [mul_sum]
    refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum ?_)
    intro i hi
    rw [abs_mul,magnitude]
    exact mul_le_mul_of_nonneg_right (hc i (mem_range.mp hi)) (by positivity)
  rw [← Nat.cast_sum] at he
  have := h.2.1
  omega

lemma extend {k n x t b b' y : ℕ} (h : Path k n x t b) (hy : y ∈ pairs k n)
    (hl : b ≤ Nat.dist x y) (hu : b + 2*Nat.dist x y ≤ b') : Path k n x (t+1) b' := by
  obtain ⟨p,hp⟩ := h
  let q := Function.update p t y
  have he : ∀ i < t, q i = p i := fun _ hi => Function.update_of_ne hi.ne _ _
  have ht : q t = y := Function.update_self _ _ _
  refine ⟨q,?_,?_,?_⟩
  · intro i hi
    by_cases hit : i=t
    · rwa [hit,ht]
    · rw [he _ (by omega)]
      exact hp.1 _ (by omega)
  · rw [sum_range_succ,ht,show (∑ i ∈ range t, Nat.dist x (q i)) =
        ∑ i ∈ range t, Nat.dist x (p i) from
          sum_congr rfl (fun i hi => by rw [he _ (mem_range.mp hi)])]
    have := hp.2.1
    omega
  · intro c hc hne
    have hc' : ∀ i < t, |c i| ≤ 2 := fun i hi => hc i (by omega)
    rw [sum_range_succ,ht,show (∑ i ∈ range t, c i * shift x (q i)) =
        ∑ i ∈ range t, c i * shift x (p i) from
          sum_congr rfl (fun i hi => by rw [he _ (mem_range.mp hi)])]
    by_cases hz : c t = 0
    · rw [hz,zero_mul,add_zero]
      obtain ⟨i,hi,hi'⟩ := hne
      have hne' : i ≠ t := by intro hit; exact hi' (hit.symm ▸ hz)
      exact hp.2.2 c hc' ⟨i,by omega,hi'⟩
    have hbig : (b:ℤ) ≤ |c t * shift x y| := by
      rw [abs_mul,magnitude]
      exact (show (b:ℤ) ≤ Nat.dist x y by exact_mod_cast hl).trans
        (le_mul_of_one_le_left (by positivity) (by rw [abs_eq_max_neg]; omega))
    have hh := bound hp hc'
    simp only [abs_eq_max_neg] at hh hbig ⊢
    omega

def Hit (k n x l u : ℕ) : Prop :=
  ∃ y ∈ pairs k n, l ≤ Nat.dist x y ∧ Nat.dist x y ≤ u

noncomputable def occupied (k n x : ℕ) (L U : ℕ → ℕ) (m : ℕ) :=
  (range m).filter fun i => Hit k n x (L i) (U i)

noncomputable def missing (k n x : ℕ) (L U : ℕ → ℕ) (m : ℕ) :=
  (range m).filter fun i => ¬ Hit k n x (L i) (U i)

def Ladder (k : ℕ) (L U : ℕ → ℕ) (m : ℕ) : Prop :=
  k ≤ L 0 ∧ ∀ i < m, L i + 2*U i ≤ L (i+1)

lemma widen {k n x t b b' : ℕ} (h : Path k n x t b) (hb : b ≤ b') : Path k n x t b' := by
  obtain ⟨p,hp,hs,ht⟩ := h
  exact ⟨p,hp,hs.trans hb,ht⟩

theorem choose {k n x m t : ℕ} {L U : ℕ → ℕ} (hl : Ladder k L U m)
    (hc : t ≤ (occupied k n x L U m).card) : Path k n x t (L m) := by
  induction m generalizing t with
  | zero =>
    simp [occupied] at hc
    subst t
    exact ⟨fun _ => 0,by simp,by simpa using hl.1,by simp⟩
  | succ m ih =>
    have ha : Ladder k L U m := ⟨hl.1,fun i hi => hl.2 i (by omega)⟩
    have hb := hl.2 m (by omega)
    by_cases hg : t ≤ (occupied k n x L U m).card
    · exact widen (ih ha hg) (by omega)
    have hnot : m ∉ occupied k n x L U m := by simp [occupied]
    have hhit : Hit k n x (L m) (U m) := by
      by_contra hneg
      simp only [occupied,range_add_one,filter_insert,hneg,ite_false] at hc
      exact hg hc
    have he : occupied k n x L U (m+1) = insert m (occupied k n x L U m) := by
      simp only [occupied,range_add_one,filter_insert,hhit,ite_true]
    rw [he,card_insert_of_notMem hnot] at hc
    obtain ⟨y,hy,hlo,hhi⟩ := hhit
    rw [show t=(t-1)+1 by omega]
    exact extend (ih ha (by omega : t-1 ≤ _)) hy hlo (by omega)

lemma partition (k n x : ℕ) (L U : ℕ → ℕ) (m : ℕ) :
    (occupied k n x L U m).card + (missing k n x L U m).card = m := by
  unfold occupied missing
  rw [card_filter_add_card_filter_not,card_range]

end GN53.Radial
#print axioms GN53.Radial.choose

namespace GN53.Radial
open Finset
open scoped Classical
set_option maxHeartbeats 1500000

def Away (n x d b : ℕ) : Prop :=
  ∀ c z : ℤ, |c| ≤ 2*(d:ℤ) → ¬(c=0 ∧ z=0) → (b:ℤ) ≤ |c*x+n*z|

lemma away_between {n x d b : ℕ} (hl : b ≤ x) (hu : 2*d*x+b ≤ n) : Away n x d b := by
  intro c z hc hne
  have hx : (2:ℤ)*d*x+b ≤ n := by exact_mod_cast hu
  have hcx := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℤ) x)
  rw [← Nat.abs_cast x,← abs_mul,Nat.abs_cast] at hcx
  by_cases hz : z=0
  · have hc0 : c ≠ 0 := fun h => hne ⟨h,hz⟩
    rw [hz,mul_zero,add_zero,abs_mul,Nat.abs_cast]
    exact (show (b:ℤ) ≤ x by omega).trans
      (le_mul_of_one_le_left (by positivity) (by rw [abs_eq_max_neg]; omega))
  have hn : (n:ℤ) ≤ |(n:ℤ)*z| := by
    rw [abs_mul,Nat.abs_cast]
    exact le_mul_of_one_le_right (by positivity) (by rw [abs_eq_max_neg]; omega)
  simp only [abs_eq_max_neg] at hn hcx ⊢
  omega

lemma finish {k n d : ℕ} {p : ℕ → ℕ} (hn : 2^k ≤ n) (hd : d=k/3)
    (hp : ∀ i < d, p i ∈ pairs k n) (hs : Safe n k d p) : target k n := by
  subst d
  have hb : ∀ i < k/3, p i ≤ n := by
    intro i hi
    have := mem_range.mp (mem_filter.mp (hp i hi)).1
    omega
  refine ⟨p,?_,bridge (lt_of_lt_of_le (by positivity) hn) hb hs⟩
  intro i hi
  obtain ⟨h1,h2,h3⟩ := mem_filter.mp (hp i hi)
  exact ⟨h2,mem_range.mp h1,h3⟩

theorem zero {k n b : ℕ} (hn : 2^k ≤ n) (hb : b ≤ n)
    (h : Path k n 0 (k/3) b) : target k n := by
  obtain ⟨p,hp⟩ := h
  refine finish hn rfl hp.1 ?_
  intro c hc he z
  by_cases hz : z=0
  · simpa [hz,shift] using hp.2.2 c hc he
  have hsmall := bound hp hc
  simp only [shift,Nat.cast_zero,sub_zero] at hsmall
  have hbig : (n:ℤ) ≤ |(n:ℤ)*z| := by
    rw [abs_mul,Nat.abs_cast]
    exact le_mul_of_one_le_right (by positivity) (by rw [abs_eq_max_neg]; omega)
  simp only [abs_eq_max_neg] at hsmall hbig ⊢
  omega

theorem pivot {k n x b t : ℕ} (hn : 2^k ≤ n) (ht : t+1=k/3) (hx : x ∈ pairs k n)
    (ha : Away n x (t+1) b) (h : Path k n x t b) : target k n := by
  obtain ⟨p,hp⟩ := h
  let q := Function.update p t x
  have he : ∀ i < t, q i = p i := fun _ hi => Function.update_of_ne hi.ne _ _
  have hq : q t = x := Function.update_self _ _ _
  refine finish (p:=q) hn ht ?_ ?_
  · intro i hi
    by_cases hit : i=t
    · rwa [hit,hq]
    · rw [he _ (by omega)]
      exact hp.1 _ (by omega)
  intro c hc hne z
  have hc' : ∀ i < t, |c i| ≤ 2 := fun i hi => hc i (by omega)
  let C := ∑ i ∈ range (t+1), c i
  have hC : |C| ≤ 2*((t+1:ℕ):ℤ) := by
    refine le_trans (abs_sum_le_sum_abs _ _) ?_
    exact (sum_le_sum (g:=fun _ => (2:ℤ)) (fun i hi => hc i (mem_range.mp hi))).trans
      (by simp [mul_comm])
  have hsum : (∑ i ∈ range (t+1), c i * q i) + n*z =
      (∑ i ∈ range t, c i * shift x (p i)) + (C*x+n*z) := by
    unfold C shift
    rw [sum_range_succ,sum_range_succ,show (∑ i ∈ range t, c i * q i) =
        ∑ i ∈ range t, c i * p i from
          sum_congr rfl (fun i hi => by rw [he _ (mem_range.mp hi)]),hq]
    simp only [mul_sub,sum_sub_distrib,← sum_mul]
    ring
  rw [hsum]
  by_cases hz : C=0 ∧ z=0
  · rw [hz.1,hz.2,zero_mul,mul_zero,add_zero,add_zero]
    apply hp.2.2 c hc'
    by_contra! hnz
    have hz' := hz.1
    unfold C at hz'
    rw [sum_range_succ,sum_eq_zero (fun i hi => hnz i (mem_range.mp hi)),zero_add] at hz'
    obtain ⟨j,hj,hj'⟩ := hne
    by_cases hjt : j=t
    · exact hj' (hjt.symm ▸ hz')
    exact hj' (hnz j (by omega))
  have hbig := ha C z hC hz
  have hsmall := bound hp hc'
  simp only [abs_eq_max_neg] at hbig hsmall ⊢
  omega


end GN53.Radial

namespace GN53.Radial
open Finset
open scoped Classical
set_option maxHeartbeats 1200000

def base (s i : ℕ) := s*5^i
def top (s i : ℕ) := 2*base s i

lemma five {k s : ℕ} (hs : k ≤ s) (m : ℕ) : Ladder k (base s) (top s) m := by
  refine ⟨by simpa [base],?_⟩
  intro i _
  unfold top base
  rw [pow_succ,← mul_assoc s (5^i) 5]
  omega

lemma base_mono (s : ℕ) : Monotone (base s) :=
  fun _ _ h => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)

lemma separated {s i j : ℕ} (hs : 0 < s) (h : i < j) : top s i < base s j := by
  apply lt_of_lt_of_le _ (base_mono s h)
  have hp : 0 < s*5^i := by positivity
  unfold top base
  rw [pow_succ,← mul_assoc s (5^i) 5]
  omega

lemma headroom {k : ℕ} (hk : 120 ≤ k) : base k (6*(k/15)) ≤ 2^k := by
  have hg : ∀ a : ℕ, 8 ≤ a → 15*(a+1) ≤ 2^a := by
    intro a ha
    induction a,ha using Nat.le_induction with
    | base => decide
    | succ a ha ih => rw [pow_succ 2 a]; omega
  let a := k/15
  have h1 : k ≤ 2^a := le_trans (by unfold a; omega) (hg a (by unfold a; omega))
  have h2 : 5^(6*a) ≤ (2:ℕ)^(14*a) := by
    rw [pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  refine (Nat.mul_le_mul h1 h2).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold a; omega)


end GN53.Radial

namespace GN53
open Finset
def cost (k d : ℕ) := (k+1)*((2*d)*((4*d+5)*((8*d+2*k+1)*k)))

def threshold (k : ℕ) := cost k (k/3) * 3^(k/3-2)



end GN53

namespace GN53
open Finset
lemma growth {a : ℕ} (ha : 20 ≤ a) : 256*a ≤ 2^a := by
  induction a, ha using Nat.le_induction with
  | base => decide
  | succ a ha ih => rw [pow_succ]; omega

def smallPrimes (a : ℕ) := (2^(17*a) : ℕ).primesLE \ range 5
end GN53

/-
The splitting argument below adapts Mathlib.NumberTheory.Bertrand,
centralBinom_le_of_no_bertrand_prime (Patrick Stevens, Bolton Bailey,
copyright 2020 Patrick Stevens, Apache 2.0). We retain the large primes.
-/
namespace GN53
open Finset Nat
set_option maxHeartbeats 1000000

def upper (n : ℕ) := (range (2*n+1)).filter fun p => p.Prime ∧ n < p

lemma central_split (n : ℕ) (hn : 2 < n) :
    n.centralBinom ≤ (2*n)^Nat.sqrt (2*n)*4^(2*n/3)*(2*n)^(upper n).card := by
  have hnpos : 0 < n := by omega
  have hpos : 1 ≤ 2*n := by omega
  let S := (range (2*n/3+1)).filter Nat.Prime
  let f := fun x => x ^ n.centralBinom.factorization x
  have hd : Disjoint S (upper n) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    have hh := mem_range.mp (mem_filter.mp hx).1
    have hh' := (mem_filter.mp hy).2.2
    omega
  have heq : (∏ x ∈ S ∪ upper n, f x) = n.centralBinom := by
    refine Eq.trans ?_ n.prod_pow_factorization_centralBinom
    apply Finset.prod_subset
    · intro x hx
      rcases mem_union.mp hx with h | h
      · have hh := mem_range.mp (mem_filter.mp h).1
        exact mem_range.mpr (by omega)
      · exact (mem_filter.mp h).1
    intro x hx hnot
    unfold f
    by_cases hp : x.Prime
    · have hx1 : x ≤ n := by
        by_contra! hh
        exact hnot (mem_union_right _ (mem_filter.mpr ⟨hx,hp,hh⟩))
      have hx2 : 2*n < 3*x := by
        by_contra! hh
        exact hnot (mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega),hp⟩))
      rw [factorization_centralBinom_of_two_mul_self_lt_three_mul hn hx1 hx2, Nat.pow_zero]
    · rw [factorization_eq_zero_of_not_prime _ hp,Nat.pow_zero]
  rw [prod_union hd] at heq
  have hfac : ∀ p, f p ≤ 2*n := fun _ => pow_factorization_choose_le (mul_pos two_pos hnpos)
  rw [← heq]
  refine Nat.mul_le_mul ?_ ?_
  · rw [← Finset.prod_filter_mul_prod_filter_not S (· ≤ Nat.sqrt (2*n))]
    refine Nat.mul_le_mul ?_ ?_
    · refine (Finset.prod_le_prod fun p _ => hfac p).trans ?_
      rw [Finset.prod_const]
      apply pow_right_mono₀ hpos
      have hc : #(Finset.Icc 1 (Nat.sqrt (2*n))) = Nat.sqrt (2*n) := by
        rw [Nat.card_Icc, Nat.add_sub_cancel]
      refine (card_le_card ?_).trans hc.le
      intro x hx
      obtain ⟨h1,h2⟩ := mem_filter.mp hx
      exact mem_Icc.mpr ⟨(mem_filter.mp h1).2.one_lt.le,h2⟩
    · refine le_trans ?_ (primorial_le_four_pow (2*n/3))
      refine (Finset.prod_le_prod fun p hp => (?_ : f p ≤ p)).trans ?_
      · obtain ⟨h1,h2⟩ := mem_filter.mp hp
        refine (pow_right_mono₀ (mem_filter.mp h1).2.one_lt.le ?_).trans (pow_one p).le
        exact Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (not_le.mp h2))
      refine Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _) ?_
      exact fun _ h _ => (mem_filter.mp h).2.one_lt.le
  · simpa using (Finset.prod_le_prod (s:=upper n) (fun p _ => hfac p))

lemma strong_growth {a : ℕ} (ha : 40 ≤ a) : 1024*a ≤ 2^(a-15) := by
  induction a, ha using Nat.le_induction with
  | base => decide
  | succ a ha ih => rw [show a+1-15 = a-15+1 by omega,pow_succ]; omega

lemma upper_card {a k : ℕ} (ha : 40 ≤ a) (hl : 18*a ≤ k) (hu : k < 18*(a+1)) :
    2^k ≤ (upper (2^k)).card * (2*(k+1)) := by
  let N := 2^k
  have h1 : 1024*a ≤ 2^a := (strong_growth ha).trans (pow_le_pow_right₀ (by decide) (by omega))
  have hN : 4 ≤ N := pow_le_pow_right₀ (a:=(2:ℕ)) (by decide) (by omega : 2 ≤ k)
  have h2 := Nat.four_pow_lt_mul_centralBinom N (by omega)
  have h3 := h2.trans_le (Nat.mul_le_mul_left N (central_split N (by omega)))
  have hp : 2*N = 2^(k+1) := by rw [pow_succ,mul_comm]
  have ht : Nat.sqrt (2*N) < 2^(17*a) := by
    rw [Nat.sqrt_lt', hp, ← pow_mul]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have h4 : 6*(k+1)*(2^(17*a)) ≤ N := by
    have h5 : 6*(k+1) ≤ 2^a := by omega
    refine (Nat.mul_le_mul_right _ h5).trans ?_
    rw [← pow_add,show a+17*a=18*a by omega]
    exact pow_le_pow_right₀ (by decide) hl
  have h6 : 6*(k+(k+1)*Nat.sqrt (2*N)) ≤ N := by
    nlinarith only [Nat.mul_le_mul_left (k+1) ht,h4]
  have h7 : 2*N < k + ((k+1)*Nat.sqrt (2*N) + 2*(2*N/3) + (k+1)*(upper N).card) := by
    apply (pow_lt_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp
    rw [pow_mul, show (2:ℕ)^2=4 by decide, pow_add 2 k, pow_add, pow_add 2 ((k+1)*_),
      pow_mul, pow_mul, pow_mul]
    simpa only [hp,show (2:ℕ)^2=4 by decide] using h3
  change N ≤ (upper N).card * (2*(k+1))
  nlinarith only [h6,h7,Nat.div_mul_le_self (2*N) 3]

end GN53

namespace GN53
open Finset
set_option maxHeartbeats 1000000

def high (a k : ℕ) := upper (2^k) \ Icc (2*2^k - 2^(17*a)) (2*2^k)

lemma high_many {a k : ℕ} (ha : 40 ≤ a) (hl : 18*a ≤ k) (hu : k < 18*(a+1)) :
    2^k ≤ (high a k).card * (4*(k+1)) := by
  have h1 := upper_card ha hl hu
  have h2 := card_le_card_sdiff_add_card (s:=upper (2^k)) (t:= Icc (2*2^k-2^(17*a)) (2*2^k))
  rw [Nat.card_Icc] at h2
  have h3 : 1 ≤ 2^(17*a) := Nat.one_le_pow _ _ (by decide)
  have h4 : (upper (2^k)).card ≤ (high a k).card + 2*2^(17*a) := by
    unfold high
    omega
  have h5 : 8*(k+1) ≤ 2^a := by
    have := (strong_growth ha).trans (pow_le_pow_right₀ (by decide) (show a-15 ≤ a by omega))
    omega
  have h6 := Nat.mul_le_mul_right (2^(17*a)) h5
  rw [← pow_add,show a+17*a=18*a by omega] at h6
  have h7 := h6.trans (pow_le_pow_right₀ (by decide) hl)
  nlinarith only [h1,h7,Nat.mul_le_mul_right (4*(k+1)) h4]

def row (a k n : ℕ) :=
  (smallPrimes a ×ˢ high a k).filter fun u => u.1+u.2 = n

lemma row_info {a k n : ℕ} (ha : 40 ≤ a) (hl : 18*a ≤ k)
    {u : ℕ × ℕ} (h : u ∈ row a k n) :
    u.1 ∈ pairs k n ∧ 2^k ≤ n ∧ n < 2*2^k ∧ Even n := by
  simp only [row,smallPrimes,high,upper,mem_filter,mem_product,mem_sdiff,Nat.mem_primesLE,
    mem_range,mem_Icc] at h
  obtain ⟨⟨⟨⟨hp,hpp⟩,hp5⟩,⟨⟨hq,hqq,hqn⟩,hq'⟩⟩,he⟩ := h
  have h1 : 2^(17*a+2) ≤ 2^k := pow_le_pow_right₀ (by decide) (by omega)
  rw [pow_add,show (2:ℕ)^2 = 4 by decide] at h1
  refine ⟨?_,by omega,by omega,?_⟩
  · simp only [pairs,mem_filter,mem_range]
    exact ⟨by omega,by omega,hpp,by rwa [show n-u.1=u.2 by omega]⟩
  · rw [← he]
    exact (hpp.odd_of_ne_two (by omega)).add_odd (hqq.odd_of_ne_two (by omega))

end GN53

namespace GN53.Radial
open Finset
open scoped Classical
set_option maxHeartbeats 1500000

def divisors (n R : ℕ) := Nat.primesLE n.sqrt \ Nat.primesLE R

def Sifted (n R p : ℕ) : Prop :=
  ∀ r : ℕ, r.Prime → r ≤ R → ¬ p ≡ n [MOD r]

lemma distinct_factor {p q n r R lo : ℕ} (hr : r.Prime) (hR : 2 ≤ R) (hr' : R < r)
    (hp : p.Prime) (hq : q.Prime) (hp5 : 5 ≤ p) (hq5 : 5 ≤ q)
    (hp' : lo ≤ p ∧ p ≤ lo+2*R) (hq' : lo ≤ q ∧ q ≤ lo+2*R)
    (h1 : p ≡ n [MOD r]) (h2 : q ≡ n [MOD r]) (hle : p ≤ q) : p=q := by
  have he : p ≡ q [MOD 2] :=
    (hp.mod_two_eq_one_iff_ne_two.mpr (by omega)).trans
      (hq.mod_two_eq_one_iff_ne_two.mpr (by omega)).symm
  have hco := (Nat.coprime_primes Nat.prime_two hr).mpr (by omega)
  have hd : 2*r ∣ q-p := hco.mul_dvd_of_dvd_of_dvd
    ((Nat.modEq_iff_dvd' hle).mp he) ((Nat.modEq_iff_dvd' hle).mp (h1.trans h2.symm))
  by_contra hne
  have := Nat.le_of_dvd (by omega : 0 < q-p) hd
  omega


end GN53.Radial

namespace GN53.Packets
open Finset Radial
open scoped Classical
set_option maxHeartbeats 1400000

def Level (r : ℤ) (j : ℕ) : Prop := (3:ℤ)^j ∣ r ∧ ¬ (3:ℤ)^(j+1) ∣ r

lemma cancel3 {r c : ℤ} {j : ℕ} (hr : Level r j) (hc : |c| ≤ 2)
    (hd : (3:ℤ)^(j+1) ∣ c*r) : c=0 := by
  obtain ⟨⟨v,hv⟩,he⟩ := hr
  have h3 : ¬ (3:ℤ) ∣ v := by
    intro h
    rw [hv,pow_succ] at he
    exact he (mul_dvd_mul_left _ h)
  rw [hv,mul_left_comm,pow_succ] at hd
  have h := (mul_dvd_mul_iff_left (by positivity : (3:ℤ)^j ≠ 0)).mp hd
  have h1 := ((show Prime (3:ℤ) by norm_num).dvd_or_dvd h).resolve_right h3
  rw [abs_le] at hc
  omega

theorem first_level {t : ℕ} {r c : ℕ → ℤ} (hr : ∀ i < t, Level (r i) i)
    (hc : ∀ i < t, |c i| ≤ 2) (he : ∃ i < t, c i ≠ 0) :
    (∑ i ∈ range t, c i*r i) ≠ 0 := by
  let j := Nat.find he
  obtain ⟨hj,hne⟩ : j < t ∧ c j ≠ 0 := Nat.find_spec he
  intro hz
  have h : (3:ℤ)^(j+1) ∣ ∑ i ∈ (range t).erase j, c i*r i := by
    refine dvd_sum ?_
    intro i hi
    obtain ⟨hne',hi'⟩ := mem_erase.mp hi
    have hit := mem_range.mp hi'
    by_cases hlt : i < j
    · have h0 : c i = 0 := by
        by_contra hi0
        exact Nat.find_min he hlt ⟨hit,hi0⟩
      rw [h0,zero_mul]
      exact dvd_zero _
    exact dvd_mul_of_dvd_right ((pow_dvd_pow 3 (by omega : j+1 ≤ i)).trans (hr i hit).1) _
  rw [← add_sum_erase _ _ (mem_range.mpr hj)] at hz
  apply hne
  apply cancel3 (hr j hj) (hc j hj)
  rw [show c j*r j = -(∑ i ∈ (range t).erase j, c i*r i) by omega]
  exact dvd_neg.mpr h

/-- The labels have distinct ternary valuations. A common rational step is allowed. -/
def Local (k n x t b u D Q E : ℕ) : Prop :=
  0 < D ∧ D*b+2*t*E ≤ Q ∧
    ∀ i < t, ∃ y ∈ pairs k n, Nat.dist x y ≤ u ∧
      ∃ r : ℤ, Level r i ∧ |(D:ℤ)*shift x y - Q*r| ≤ E

def Chunk (k n x t b B : ℕ) : Prop :=
  ∃ p : ℕ → ℕ, (∀ i < t, p i ∈ pairs k n) ∧ b + 2*(∑ i ∈ range t, Nat.dist x (p i)) ≤ B ∧
  ∀ c : ℕ → ℤ, (∀ i < t, |c i| ≤ 2) → (∃ i < t, c i ≠ 0) →
    (b:ℤ) ≤ |∑ i ∈ range t, c i * shift x (p i)|

theorem from_local {k n x t b B u D Q E : ℕ} (h : Local k n x t b u D Q E)
    (hcap : b+2*t*u ≤ B) : Chunk k n x t b B := by
  obtain ⟨hD,hslack,h⟩ := h
  have H : ∀ i < t, ∃ y : ℕ, ∃ r : ℤ, y ∈ pairs k n ∧ Nat.dist x y ≤ u ∧
        Level r i ∧ |(D:ℤ)*shift x y-Q*r| ≤ E := by
    intro i hi
    obtain ⟨y,hy,hu,r,hr,he⟩ := h i hi
    exact ⟨y,r,hy,hu,hr,he⟩
  choose! p r hp hu hr herr using H
  refine ⟨p,hp,?_,?_⟩
  · have ht : (∑ i ∈ range t, Nat.dist x (p i)) ≤ t*u := by
      refine (sum_le_sum (g:=fun _ => u) (fun i hi => hu i (mem_range.mp hi))).trans ?_
      simp
    rw [mul_assoc] at hcap
    omega
  intro c hc hne
  have hnz := first_level hr hc hne
  have hbig : (Q:ℤ) ≤ |(Q:ℤ)*(∑ i ∈ range t, c i*r i)| := by
    rw [abs_mul,Nat.abs_cast]
    exact le_mul_of_one_le_right (by positivity) (by rw [abs_eq_max_neg]; omega)
  have he : |(D:ℤ)*(∑ i ∈ range t, c i*shift x (p i)) -
      (Q:ℤ)*(∑ i ∈ range t, c i*r i)| ≤ 2*(t:ℤ)*E := by
    rw [mul_sum,mul_sum,← sum_sub_distrib]
    refine le_trans (abs_sum_le_sum_abs _ _) ?_
    refine le_trans (sum_le_sum (g:=fun _ => 2*(E:ℤ)) ?_) (by simp; exact le_of_eq (by ring))
    intro i hi
    rw [mul_left_comm (D:ℤ),mul_left_comm (Q:ℤ),← mul_sub,abs_mul]
    exact mul_le_mul (hc i (mem_range.mp hi)) (herr i (mem_range.mp hi))
      (abs_nonneg _) (by decide)
  have hs : (D:ℤ)*b+2*(t:ℤ)*E ≤ Q := by exact_mod_cast hslack
  apply le_of_mul_le_mul_left _ (show (0:ℤ) < D by omega)
  rw [← Nat.abs_cast D,← abs_mul,Nat.abs_cast]
  simp only [abs_eq_max_neg] at he hbig ⊢
  omega

#print axioms first_level
#print axioms from_local

theorem append {k n x t b l B : ℕ} (h1 : Path k n x t b) (h2 : Chunk k n x l b B) :
    Path k n x (t+l) B := by
  obtain ⟨p,hp⟩ := h1
  obtain ⟨y,hy,hcost,hsep⟩ := h2
  let q := fun i => if i<t then p i else y (i-t)
  have he : ∀ i < t, q i = p i := fun i hi => by simp [q,hi]
  have he' : ∀ i, q (t+i) = y i := fun i => by simp [q]
  refine ⟨q,?_,?_,?_⟩
  · intro i hi
    by_cases ht : i < t
    · rw [he i ht]
      exact hp.1 i ht
    · simp only [q,ht,ite_false]
      exact hy _ (by omega)
  · rw [sum_range_add]
    simp only [he']
    rw [show (∑ i ∈ range t, Nat.dist x (q i)) = ∑ i ∈ range t, Nat.dist x (p i) from
      sum_congr rfl (fun i hi => by rw [he i (mem_range.mp hi)])]
    have := hp.2.1
    omega
  intro c hc hne
  rw [sum_range_add]
  simp only [he']
  rw [show (∑ i ∈ range t, c i*shift x (q i)) = ∑ i ∈ range t, c i*shift x (p i) from
    sum_congr rfl (fun i hi => by rw [he i (mem_range.mp hi)])]
  have hc' : ∀ i < t, |c i| ≤ 2 := fun i hi => hc i (by omega)
  by_cases h : ∃ i < l, c (t+i) ≠ 0
  · have hy' := hsep (fun i => c (t+i)) (fun i hi => hc _ (by omega)) h
    have hp' := bound hp hc'
    simp only [abs_eq_max_neg] at hy' hp' ⊢
    omega
  push Not at h
  rw [sum_eq_zero (s:=range l) (f:=fun i => c (t+i)*shift x (y i))
    (fun i hi => by rw [h i (mem_range.mp hi),zero_mul]),add_zero]
  apply hp.2.2 c hc'
  obtain ⟨j,hj,hj'⟩ := hne
  refine ⟨j,?_,hj'⟩
  by_contra! hge
  exact hj' (by simpa only [Nat.add_sub_of_le hge] using h (j-t) (by omega))

lemma trim {k n x t l b : ℕ} (h : Path k n x t b) (hl : l ≤ t) : Path k n x l b := by
  obtain ⟨p,hp,hb,hsep⟩ := h
  have hsub := range_mono hl
  refine ⟨p,fun i hi => hp i (by omega),?_,?_⟩
  · exact le_trans (Nat.add_le_add_right
      (Nat.mul_le_mul_left 2 (sum_le_sum_of_subset hsub)) _) hb
  intro c hc hne
  let f := fun i => if i<l then c i else 0
  have hf : ∀ i<t, |f i| ≤ 2 := by
    intro i _
    unfold f
    split
    · exact hc i (by assumption)
    · norm_num
  have he : ∃ i<t, f i ≠ 0 := by
    obtain ⟨i,hi,h1⟩ := hne
    exact ⟨i,by omega,by simpa [f,hi] using h1⟩
  have h' := hsep f hf he
  rw [← sum_subset hsub (f:=fun i => f i*shift x (p i))
    (fun i _ hi => by simp [f,mem_range.mpr.mt hi])] at h'
  rwa [sum_congr (s₁:=range l) (f:=fun i => f i*shift x (p i)) (g:=fun i => c i*shift x (p i))
    rfl (fun i hi => by simp [f,mem_range.mp hi])] at h'

lemma plain {k n x t l b : ℕ} (h : Path k n x t b) :
    Path k n x (t+(occupied k n x (base b) (top b) l).card) (base b l) := by
  induction l with
  | zero => rw [show occupied k n x (base b) (top b) 0 = ∅ by ext; simp [occupied]]; simpa [base] using h
  | succ l ih =>
    have hb := (five (le_refl b) (l+1)).2 l (by omega)
    by_cases hh : Hit k n x (base b l) (top b l)
    · have hnot : l ∉ occupied k n x (base b) (top b) l := by simp [occupied]
      have he : occupied k n x (base b) (top b) (l+1) =
          insert l (occupied k n x (base b) (top b) l) := by
        simp only [occupied,range_add_one,filter_insert,hh,ite_true]
      rw [he,card_insert_of_notMem hnot,← add_assoc]
      obtain ⟨y,hy,hlo,hhi⟩ := hh
      exact Radial.extend ih hy hlo (by omega)
    · have he : occupied k n x (base b) (top b) (l+1) =
          occupied k n x (base b) (top b) l := by
        simp only [occupied,range_add_one,filter_insert,hh,ite_false]
      rw [he]
      exact widen ih (by omega)

#print axioms append
#print axioms trim
#print axioms plain

def Seven (k n x b : ℕ) : Prop :=
  ∀ i < 7, ∃ y ∈ pairs k n, 625*b ≤ Nat.dist x y ∧ Nat.dist x y ≤ 1116*b ∧
    ∃ r : ℤ, Level r i ∧ |50*shift x y - 65*(b:ℤ)*r| ≤ b

theorem seven_chunk {k n x b : ℕ} (h : Seven k n x b) :
    Chunk k n x 7 b (base b 6) := by
  apply from_local (u:=1116*b) (D:=50) (Q:=65*b) (E:=b)
  · refine ⟨by decide,by omega,?_⟩
    intro i hi
    obtain ⟨p,hp,_,hu,r,hr,he⟩ := h i hi
    exact ⟨p,hp,hu,r,hr,by push_cast; exact he⟩
  · unfold base; omega

noncomputable def Ordinary (k n x b l : ℕ) := (occupied k n x (base b) (top b) l).card

lemma base_add (s a l : ℕ) : base s (a+l) = base (base s a) l := by
  unfold base
  rw [pow_add,mul_assoc]

lemma ordinary_split (k n x b a l : ℕ) : Ordinary k n x b (a+l) =
    Ordinary k n x b a + Ordinary k n x (base b a) l := by
  unfold Ordinary occupied
  simp only [card_filter]
  rw [sum_range_add]
  congr 1
  apply sum_congr rfl
  intro i _
  unfold top
  rw [base_add]

noncomputable def credit (k n x b : ℕ) := if Seven k n x b then 7 else Ordinary k n x b 6

lemma basic_bound (k n x b l : ℕ) : Ordinary k n x b l ≤ l := by
  exact le_trans (card_le_card (filter_subset _ _)) (card_range _).le

theorem credit_path {k n x t b : ℕ} (h : Path k n x t b) :
    Path k n x (t+credit k n x b) (base b 6) := by
  unfold credit
  split
  · exact append h (seven_chunk (by assumption))
  · exact plain h

noncomputable def score (k n x s g : ℕ) :=
  ∑ i ∈ range g, credit k n x (base s (6*i))

theorem scored {k n x s g : ℕ} (hs : k ≤ s) :
    Path k n x (score k n x s g) (base s (6*g)) := by
  induction g with
  | zero =>
    rw [show score k n x s 0 = 0 by simp [score]]
    exact ⟨fun _ => 0,by simp,by simpa [base] using hs,by simp⟩
  | succ g ih =>
    unfold score
    rw [sum_range_succ,mul_add,mul_one,base_add]
    exact credit_path ih

noncomputable def extra (k n x b : ℕ) :=
  if Seven k n x b then 7 - Ordinary k n x b 6 else 0

theorem exact_gain (k n x s g : ℕ) :
    score k n x s g = Ordinary k n x s (6*g) +
      ∑ i ∈ range g, extra k n x (base s (6*i)) := by
  induction g with
  | zero =>
    have h := basic_bound k n x s 0
    simp [score,show Ordinary k n x s 0 = 0 by omega]
  | succ g ih =>
    have he : score k n x s (g+1) = score k n x s g + credit k n x (base s (6*g)) := by
      unfold score
      rw [sum_range_succ]
    rw [he,ih,sum_range_succ,mul_add,mul_one,ordinary_split]
    have := basic_bound k n x (base s (6*g)) 6
    unfold credit extra
    split <;> omega

theorem at_zero {k n s g : ℕ} (hn : 2^k ≤ n) (hs : k ≤ s) (hb : base s (6*g) ≤ n)
    (hc : k/3 ≤ score k n 0 s g) : target k n :=
  zero hn hb (trim (scored hs) hc)

theorem at_pivot {k n x s g : ℕ} (hk : 20 ≤ k) (hn : 2^k ≤ n) (hs : k ≤ s)
    (hx : x ∈ pairs k n) (ha : Away n x (k/3) (base s (6*g)))
    (hc : k/3-1 ≤ score k n x s g) : target k n := by
  have ht : k/3-1+1=k/3 := by omega
  exact pivot hn ht hx (by rw [ht]; exact ha) (trim (scored hs) hc)
#print axioms seven_chunk
#print axioms exact_gain
#print axioms at_zero
#print axioms at_pivot

def band (k n x L W : ℕ) :=
  (pairs k n).filter (fun y => x+L ≤ y ∧ y < x+L+W)

def Sourced (k n x t b B L W : ℕ) : Prop :=
  ∃ p : ℕ → ℕ, (∀ i < t, p i ∈ band k n x L W) ∧ b + 2*(∑ i ∈ range t, Nat.dist x (p i)) ≤ B ∧
  ∀ c : ℕ → ℤ, (∀ i < t, |c i| ≤ 2) → (∃ i < t, c i ≠ 0) →
    (b:ℤ) ≤ |∑ i ∈ range t, c i * shift x (p i)|

theorem sourced {k n x t b B L W : ℕ} (hb : 0 < b) (ht : 2 ≤ t)
    (hL : 2*t*W + b ≤ L) (hB : b + 2*t*(L+W) ≤ B)
    (hc : b * 3^(t-2) < (band k n x L W).card) : Sourced k n x t b B L W := by
  have hmap : ∀ p ∈ band k n x L W, p%b ∈ range b :=
    fun _ _ => mem_range.mpr (Nat.mod_lt _ hb)
  obtain ⟨v,_,hv⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to (n:=3^(t-2)) hmap
    (by rw [card_range]; exact hc)
  obtain ⟨p,hp,ha⟩ := tree (t-2) _ hv
  rw [Nat.sub_add_cancel ht] at hp ha
  have hp' : ∀ i<t, p i ∈ pairs k n ∧ (x+L ≤ p i ∧ p i < x+L+W) ∧ p i % b = v := by
    intro i hi
    obtain ⟨h1,h2⟩ := mem_filter.mp (hp _ hi)
    exact ⟨(mem_filter.mp h1).1,(mem_filter.mp h1).2,h2⟩
  refine ⟨p,fun i hi => (mem_filter.mp (hp i hi)).1,?_,?_⟩
  · have hh : (∑ i ∈ range t, Nat.dist x (p i)) ≤ t*(L+W) := by
      refine (sum_le_sum (g:=fun _ => L+W) ?_).trans (by simp)
      intro i hi
      have := (hp' i (mem_range.mp hi)).2.1
      rw [Nat.dist_eq_sub_of_le (by omega : x ≤ p i)]
      omega
    rw [mul_assoc] at hB
    omega
  intro c hc he
  let C := ∑ i ∈ range t, c i
  by_cases hz : C = 0
  · have h0 : (∑ i ∈ range t, c i * shift x (p i)) =
        ∑ i ∈ range t, c i * (p i:ℤ) := by
      unfold shift
      simp only [mul_sub,sum_sub_distrib,← sum_mul]
      unfold C at hz
      rw [hz,zero_mul,sub_zero]
    rw [h0]
    have hne : (∑ i ∈ range t, c i*(p i:ℤ)) ≠ 0 := by
      intro h
      obtain ⟨i,hi,hc'⟩ := he
      exact hc' (ha c hc hz h i hi)
    have hd : (b:ℤ) ∣ ∑ i ∈ range t, c i*(p i:ℤ) := by
      have h : (∑ i ∈ range t, c i*(p i:ℤ)) ≡ C*p 0 [ZMOD (b:ℤ)] := by
        unfold C
        rw [sum_mul]
        refine Int.ModEq.sum fun i hi => Int.ModEq.mul_left _ ?_
        exact Int.natCast_modEq_iff.mpr
          ((hp' i (mem_range.mp hi)).2.2.trans (hp' 0 (by omega)).2.2.symm)
      rw [hz,zero_mul,Int.modEq_zero_iff_dvd] at h
      exact h
    exact Int.le_of_dvd (abs_pos.mpr hne) (by
      rcases le_total 0 (∑ i ∈ range t, c i*(p i:ℤ)) with h|h
      · rwa [abs_of_nonneg h]
      · rwa [abs_of_nonpos h,dvd_neg])
  have hbig : (L:ℤ) ≤ |C*L| := by
    rw [abs_mul,Nat.abs_cast]
    exact le_mul_of_one_le_left (by positivity) (by rw [abs_eq_max_neg]; omega)
  have hsmall : |(∑ i ∈ range t, c i*shift x (p i)) - C*L| ≤ 2*(t:ℤ)*W := by
    unfold C
    rw [sum_mul,← sum_sub_distrib]
    refine le_trans (abs_sum_le_sum_abs _ _) ?_
    refine le_trans (sum_le_sum (g:=fun _ => 2*(W:ℤ)) ?_) (by simp; exact le_of_eq (by ring))
    intro i hi
    have := (hp' i (mem_range.mp hi)).2.1
    rw [← mul_sub,abs_mul]
    apply mul_le_mul (hc i (mem_range.mp hi)) _ (abs_nonneg _) (by decide)
    unfold shift
    rw [abs_eq_max_neg]
    omega
  have hl : 2*(t:ℤ)*W+b ≤ L := by exact_mod_cast hL
  simp only [abs_eq_max_neg] at hbig hsmall ⊢
  omega
theorem local_count {k n x t b B L W : ℕ} (hb : 0 < b) (ht : 2 ≤ t)
    (hL : 2*t*W + b ≤ L) (hB : b + 2*t*(L+W) ≤ B)
    (hc : b * 3^(t-2) < (band k n x L W).card) : Chunk k n x t b B := by
  obtain ⟨p,hp,hh⟩ := sourced hb ht hL hB hc
  exact ⟨p,fun i hi => (mem_filter.mp (hp i hi)).1,hh⟩
#print axioms local_count

lemma growth5 {u : ℕ} (hu : 4 ≤ u) : 56*u+1 ≤ (5:ℕ)^u := by
  induction u,hu using Nat.le_induction with
  | base => decide
  | succ u hu ih => rw [pow_succ 5 u]; omega

lemma dense_budget {b u : ℕ} (hu : 4 ≤ u) :
    2*(14*u)*base b (10*u) + b ≤ base b (12*u) ∧
    b + 2*(14*u)*(base b (12*u)+base b (10*u)) ≤ base b (13*u) := by
  have hg := growth5 hu
  have hm : ∀ i : ℕ, b ≤ base b i := fun i => Nat.le_mul_of_pos_right _ (by positivity)
  have hstep : ∀ i : ℕ, (56*u+1)*base b i ≤ base b (i+u) := by
    intro i
    rw [base_add,mul_comm]
    exact Nat.mul_le_mul_left _ hg
  constructor
  · refine le_trans ?_ ((hstep (10*u)).trans (base_mono b (by omega : 10*u+u ≤ 12*u)))
    nlinarith only [hm (10*u),Nat.zero_le (u*base b (10*u))]
  · rw [show 13*u=12*u+u by omega]
    refine le_trans ?_ (hstep (12*u))
    have hh := Nat.mul_le_mul_left u (base_mono b (by omega : 10*u ≤ 12*u))
    nlinarith only [hh,hm (12*u)]

def Rich (k n x b u : ℕ) : Prop :=
  b*3^(14*u-2) < (band k n x (base b (12*u)) (base b (10*u))).card

theorem rich_chunk {k n x b u : ℕ} (hb : 0 < b) (hu : 4 ≤ u) (hr : Rich k n x b u) :
    Chunk k n x (14*u) b (base b (13*u)) :=
  local_count hb (by omega) (dense_budget hu).1 (dense_budget hu).2 hr

/-- Earlier groups, one dense window, and any later ordinary windows can be spliced. -/
theorem mixed {k n x s g u : ℕ} (hk : 20 ≤ k) (hs : k ≤ s) (hu : 4 ≤ u)
    (hr : Rich k n x (base s (6*g)) u) (l : ℕ) :
    Path k n x
      (score k n x s g + 14*u + Ordinary k n x (base s (6*g+13*u)) l)
      (base s (6*g+13*u+l)) := by
  have hb : 0 < base s (6*g) := by
    have : 0 < s := by omega
    unfold base; positivity
  have step := append (scored (g:=g) hs) (rich_chunk hb hu hr)
  rw [base_add s (6*g+13*u) l,base_add s (6*g) (13*u)]
  exact plain step

def blockSize (k : ℕ) := (k+41)/42

lemma whole_budget {k : ℕ} (hk : 169 ≤ k) :
    4 ≤ blockSize k ∧ k/3 ≤ 14*blockSize k ∧ base k (13*blockSize k) ≤ 2^k := by
  let u := blockSize k
  have hu : 5 ≤ u := by unfold u blockSize; omega
  have hg : ∀ j ≥ 5, 42*j ≤ (2:ℕ)^(2*j) := by
    intro j hj
    induction j,hj using Nat.le_induction with
    | base => decide
    | succ j hj ih => rw [mul_add 2 j 1,pow_add]; omega
  have h1 : k ≤ 2^(2*u) := le_trans (by unfold u blockSize; omega) (hg u hu)
  have h2 : 5^(13*u) ≤ (2:ℕ)^(31*u) := by
    rw [pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  refine ⟨by unfold blockSize; omega,by unfold blockSize; omega,(Nat.mul_le_mul h1 h2).trans ?_⟩
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold u blockSize; omega)

theorem one_band {k n : ℕ} (hk : 169 ≤ k) (hn : 2^k ≤ n)
    (hc : k * 3^(k/3-2) <
      (band k n 0 (base k (12*blockSize k)) (base k (10*blockSize k))).card) :
    target k n := by
  obtain ⟨hu,ht,hB⟩ := whole_budget hk
  obtain ⟨h1,h2⟩ := dense_budget (b:=k) hu
  have h3 : 2*(k/3)*base k (10*blockSize k)+k ≤ base k (12*blockSize k) :=
    le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left 2 ht)) _) h1
  have h4 := le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left 2 ht)) _) h2
  obtain ⟨p,hp,hs,he⟩ := local_count (by omega : 0 < k) (by omega : 2 ≤ k/3) h3 h4 hc
  exact zero hn (hB.trans hn) ⟨p,hp,by omega,he⟩

#print axioms rich_chunk
#print axioms mixed
#print axioms one_band

def limit (k : ℕ) := k*3^(k/3-2)
def scale (k : ℕ) := 128*(k+1)^4*3^(k/3-2)
def idx (k : ℕ) := Nat.log 2 (scale k) + 1
def lower (k : ℕ) := 2^(idx k)
def width (k : ℕ) := lower k / (k+1)

lemma scale_bounds (k : ℕ) : scale k < lower k ∧ lower k ≤ 2*scale k := by
  refine ⟨Nat.lt_pow_succ_log_self (by decide) _,?_⟩
  unfold lower idx
  rw [pow_succ,mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by unfold scale; positivity))

lemma cheaper {k : ℕ} (hk : 2200 ≤ k) : lower k ≤ threshold k := by
  refine (scale_bounds k).2.trans ?_
  have hd : 256*(k+1) ≤ 2*(k/3)*k := by
    have h : 512 ≤ 2*(k/3) := by omega
    have := Nat.mul_le_mul_right k h
    omega
  have hc : 256*(k+1)^4 ≤ cost k (k/3) := by
    calc
      _ = (k+1)*((256*(k+1))*((k+1)*(k+1))) := by ring
      _ ≤ (k+1)*((2*(k/3)*k)*((4*(k/3)+5)*(8*(k/3)+2*k+1))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul hd (Nat.mul_le_mul (by omega) (by omega)))
      _ = _ := by unfold cost; ring
  unfold scale threshold
  rw [← mul_assoc,← mul_assoc]
  exact Nat.mul_le_mul_right _ hc

set_option exponentiation.threshold 1024 in
lemma window_range {k : ℕ} (hk : 2200 ≤ k) :
    720 ≤ idx k ∧ 2*lower k ≤ 2^(17*(k/18)) ∧
    6*(k+1)*lower k ≤ 2^k := by
  let a := k/18
  have ha : 20 ≤ a := by unfold a; omega
  have h0 := growth ha
  have h1 : 8*(k+1) ≤ 2^a := by unfold a at *; omega
  have h2 : 512*(k+1)^4 ≤ 2^(4*a) := by
    have hh := Nat.pow_le_pow_left h1 4
    rw [mul_pow,← pow_mul,mul_comm a 4] at hh
    exact (Nat.mul_le_mul_right _ (by decide : (512:ℕ) ≤ 8^4)).trans hh
  have h3 : 3^(k/3-2) ≤ (2:ℕ)^(13*a) := by
    calc
      _ ≤ 4^(k/3-2) := Nat.pow_le_pow_left (by decide) _
      _ = 2^(2*(k/3-2)) := by rw [pow_mul,show (2:ℕ)^2=4 by decide]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by unfold a; omega)
  have h4 : 2*lower k ≤ 2^(17*a) := by
    refine (Nat.mul_le_mul_left 2 (scale_bounds k).2).trans ?_
    calc
      _ = 512*(k+1)^4*3^(k/3-2) := by unfold scale; ring
      _ ≤ 2^(4*a)*2^(13*a) := Nat.mul_le_mul h2 h3
      _ = _ := by rw [← pow_add,show 4*a+13*a=17*a by omega]
  refine ⟨?_,h4,?_⟩
  · have h5 : 2^720 ≤ scale k := by
      unfold scale
      refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by positivity))
      exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 720 ≤ k/3-2)).trans
        (Nat.pow_le_pow_left (by decide) _)
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (h5.trans (scale_bounds k).1.le)
  · have h5 : lower k ≤ 2^(17*a) := by omega
    refine (Nat.mul_le_mul (by omega : 6*(k+1) ≤ 2^a) h5).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold a; omega)

lemma upper_supply {k : ℕ} (hk : 2200 ≤ k) :
    2*(k+1)*(16*(k+1)*limit k) < (upper (lower k)).card := by
  obtain ⟨hj,_,hw⟩ := window_range hk
  have hcnt := upper_card (a:=idx k/18) (k:=idx k) (by omega) (by omega) (by omega)
  have hjk : idx k ≤ k := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    change lower k ≤ 2^k
    exact le_trans (Nat.le_mul_of_pos_left _ (by positivity)) hw
  apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ 2*(idx k+1))
  refine lt_of_lt_of_le ?_ hcnt
  refine lt_of_le_of_lt ?_ (scale_bounds k).1
  calc
    _ ≤ (2*(k+1)*(16*(k+1)*((k+1)*3^(k/3-2)))) * (2*(k+1)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_right _ (Nat.le_succ _)))) (by omega)
    _ = 64*(k+1)^4*3^(k/3-2) := by ring
    _ ≤ scale k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
#print axioms cheaper
#print axioms upper_supply

lemma width_info {k : ℕ} (hk : 2200 ≤ k) :
    k+1 ≤ width k ∧ (k+1)*width k ≤ lower k ∧ lower k ≤ 2*(k+1)*width k := by
  have h0 : (k+1)^2 ≤ lower k := by
    refine le_trans ?_ (scale_bounds k).1.le
    unfold scale
    exact (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 4)).trans
      ((Nat.le_mul_of_pos_left _ (by decide : 0 < 128)).trans (Nat.le_mul_of_pos_right _ (by positivity)))
  have hw : k+1 ≤ width k := by
    rw [sq] at h0
    exact (Nat.le_div_iff_mul_le (by omega)).mpr h0
  have h1 : lower k < (k+1)*(width k+1) := Nat.lt_mul_div_succ _ (by omega)
  have h2 : k+1 ≤ (k+1)*width k := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨hw,Nat.mul_div_le _ _,?_⟩
  rw [mul_add,mul_one] at h1
  rw [mul_assoc]
  omega

structure Patch (k : ℕ) (L : ℕ) (P : Finset ℕ) : Prop where
  small : P ⊆ smallPrimes (k/18)
  span : ∀ p ∈ P, L ≤ p ∧ p < L+width k
  low : 2*(k/3)*width k+k ≤ L
  cap : k+2*(k/3)*(L+width k) ≤ 2^k
  plenty : 16*(k+1)*limit k < P.card
  location : lower k ≤ L ∧ L ≤ 2*lower k

theorem fixed_patch {k : ℕ} (hk : 2200 ≤ k) : ∃ L P, Patch k L P := by
  let W := width k
  let M := lower k
  let f := fun p : ℕ => (p-(M+1))/W
  obtain ⟨hw,hwm,hmw⟩ := width_info hk
  change k+1 ≤ W at hw
  change (k+1)*W ≤ M at hwm
  change M ≤ 2*(k+1)*W at hmw
  have hm : W ≤ M := le_trans (Nat.le_mul_of_pos_left _ (by positivity)) hwm
  have hmap : ∀ p ∈ upper M, f p ∈ range (2*(k+1)) := by
    intro p hp
    have h := mem_range.mp (mem_filter.mp hp).1
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul (by omega : 0 < W)).mpr (by omega))
  obtain ⟨i,_,hi⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (n:=16*(k+1)*limit k) hmap (by rw [card_range]; exact upper_supply hk)
  let P := (upper M).filter (fun p => f p = i)
  let L := M+1+i*W
  have hspan : ∀ p ∈ P, L ≤ p ∧ p < L+W := by
    intro p hp
    obtain ⟨hu,hi⟩ := mem_filter.mp hp
    have h := (mem_filter.mp hu).2.2
    have hlo := Nat.div_mul_le_self (p-(M+1)) W
    have hhi := Nat.lt_mul_div_succ (p-(M+1)) (by omega : 0 < W)
    unfold f at hi
    rw [hi] at hlo hhi
    rw [mul_add,mul_one,mul_comm W i] at hhi
    unfold L
    omega
  have hl : M ≤ L := by unfold L; omega
  have hu : L ≤ 2*M := by
    obtain ⟨p,hp⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hi)
    have h := (hspan p hp).1
    have := mem_range.mp (mem_filter.mp (mem_filter.mp hp).1).1
    omega
  obtain ⟨_,hh,hcap⟩ := window_range hk
  change 2*M ≤ _ at hh
  change 6*(k+1)*M ≤ _ at hcap
  refine ⟨L,P,?_,hspan,?_,?_,hi,hl,hu⟩
  · intro p hp
    obtain ⟨hp',_⟩ := mem_filter.mp hp
    obtain ⟨hr,hpr,hgt⟩ := mem_filter.mp hp'
    have h := mem_range.mp hr
    exact mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨by omega,hpr⟩,fun h' => by
      have := mem_range.mp h'; omega⟩
  · change 2*(k/3)*W+k ≤ L
    have h := Nat.mul_le_mul_right W (by omega : 2*(k/3)+1 ≤ k+1)
    rw [add_mul,one_mul] at h
    omega
  · change k+2*(k/3)*(L+W) ≤ _
    have h := Nat.mul_le_mul (by omega : 2*(k/3) ≤ k+1) (by omega : L+W ≤ 3*M)
    nlinarith only [h,hcap,hw,hm,Nat.zero_le (k*M)]
#print axioms fixed_patch

def Inside (k n L W : ℕ) : Prop :=
  ∃ p : ℕ → ℕ, (∀ i < k/3, p i ∈ band k n 0 L W) ∧
    ∀ f g : ℕ → ℕ, (∀ i < k/3, f i < 3 ∧ g i < 3) → (∃ i < k/3, f i ≠ g i) →
      k ≤ Nat.dist (code n (k/3) p f) (code n (k/3) p g) ∧
      Nat.dist (code n (k/3) p f) (code n (k/3) p g) + k ≤ n

lemma inside_band {k n L W : ℕ} (hk : 20 ≤ k) (hn : 2^k ≤ n)
    (hL : 2*(k/3)*W+k ≤ L) (hc : k+2*(k/3)*(L+W) ≤ 2^k)
    (h : limit k < (band k n 0 L W).card) : Inside k n L W := by
  obtain ⟨p,hp,hs,hsep⟩ := sourced (by omega : 0 < k) (by omega : 2 ≤ k/3) hL hc h
  have hb : ∀ i < k/3, p i ≤ n := by
    intro i hi
    have := mem_range.mp (mem_filter.mp (mem_filter.mp (hp i hi)).1).1
    omega
  have hr : Raw k n 0 (k/3) (2^k) p :=
    ⟨fun i hi => (mem_filter.mp (hp i hi)).1,by omega,hsep⟩
  refine ⟨p,hp,bridge (lt_of_lt_of_le (by positivity) hn) hb ?_⟩
  intro c hh he z
  by_cases hz : z=0
  · simpa [hz,shift] using hsep c hh he
  have hsmall := bound hr hh
  simp only [shift,Nat.cast_zero,sub_zero] at hsmall
  have hbig : (n:ℤ) ≤ |(n:ℤ)*z| := by
    rw [abs_mul,Nat.abs_cast]
    exact le_mul_of_one_le_right (by positivity) (by rw [abs_eq_max_neg]; omega)
  simp only [abs_eq_max_neg] at hsmall hbig ⊢
  omega

lemma original {k n L W : ℕ} (h : Inside k n L W) : target k n := by
  obtain ⟨p,hp,hsep⟩ := h
  refine ⟨p,?_,hsep⟩
  intro i hi
  obtain ⟨h1,h2,h3⟩ := mem_filter.mp (mem_filter.mp (hp i hi)).1
  exact ⟨h2,mem_range.mp h1,h3⟩


open GN53.Switch

def ceilingRoot (k : ℕ) := 2^(k/2+1)
def spanLen (k R : ℕ) := width k / R + 2
def lossC : ℕ := 16528*3*256^4

lemma widths {k : ℕ} (hk : 5000 ≤ k) :
    ceilingRoot k * 2^(k/100) ≤ width k ∧
    width k ≤ 256*(k+1)^3*3^(k/3-2) ∧ 6*(k+1)^2 * width k ≤ 2^k := by
  have hw := width_info (by omega : 2200 ≤ k)
  have hu := (scale_bounds k).2
  have hl := (scale_bounds k).1.le
  refine ⟨?_,?_,?_⟩
  · have hlow : 32*3^(k/3-2) ≤ width k := by
      apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*(k+1))
      refine le_trans ?_ (hl.trans hw.2.2)
      calc
        _ = 64*(k+1)*3^(k/3-2) := by ring
        _ ≤ scale k := Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide)
          (by simpa using Nat.pow_le_pow_right (by omega : 0 < k+1) (by decide : 1 ≤ 4)))
    refine le_trans ?_ ((Nat.le_mul_of_pos_left _ (by decide : 0 < 32)).trans hlow)
    unfold ceilingRoot
    rw [← pow_add]
    calc
      _ ≤ 2^(19*(k/36-1)) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ 3^(12*(k/36-1)) := by
        rw [pow_mul,pow_mul]
        exact Nat.pow_le_pow_left (by decide) _
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  · apply le_of_mul_le_mul_left _ (by positivity : 0 < k+1)
    exact hw.2.1.trans (hu.trans_eq (by unfold scale; ring))
  · calc
      _ = 6*(k+1)*((k+1)*width k) := by ring
      _ ≤ 6*(k+1)*lower k := Nat.mul_le_mul_left _ hw.2.1
      _ ≤ 2^k := (window_range (by omega : 2200 ≤ k)).2.2

lemma ceiling_ge (k : ℕ) : 2*2^k ≤ (ceilingRoot k)^2 := by
  unfold ceilingRoot
  rw [← pow_succ',← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)


lemma span_estimates {k R : ℕ} (hk : 5000 ≤ k)
    (hr : R ≤ ceilingRoot k) (hr0 : 0 < R) (h3 : 6*width k ≤ R^2) :
    2^(k/100) ≤ spanLen k R ∧ spanLen k R ≤ R ∧
    width k + R ≤ spanLen k R * R ∧ spanLen k R * (2*R) ≤ 3*2*width k ∧
    R ≤ width k := by
  have h0 := (widths hk).1
  have h1 : R*2^(k/100) ≤ width k := (Nat.mul_le_mul_right _ hr).trans h0
  have hw : R ≤ width k := (Nat.le_mul_of_pos_right _ (by positivity)).trans h1
  have hu : spanLen k R * R ≤ 3*width k := by
    unfold spanLen
    rw [add_mul]
    have := Nat.div_mul_le_self (width k) R
    omega
  refine ⟨le_trans ((Nat.le_div_iff_mul_le hr0).mpr (by rw [mul_comm]; exact h1))
    (Nat.le_add_right _ 2),?_,?_,?_,hw⟩
  · apply le_of_mul_le_mul_right _ hr0
    rw [← sq]
    omega
  · have ha := Nat.lt_mul_div_succ (width k) hr0
    unfold spanLen
    rw [add_mul,mul_comm _ R]
    rw [mul_add,mul_one] at ha
    omega
  · rw [mul_left_comm,show 3*2*width k = 2*(3*width k) by ring]
    exact Nat.mul_le_mul_left 2 hu

lemma ratio_budget {k n D : ℕ} (hk : 5000 ≤ k) (hn : 2^k ≤ n) (hu : n < 2*2^k)
    (hd : 16*lossC^2*D^2 ≤ k) :
    (lossC:ℝ) * ((n:ℝ)/n.totient) * D ≤ (k:ℝ) := by
  have h1 := ratio_block hn hu (by omega)
  have h2 : 16*(lossC:ℝ)^2*(D:ℝ)^2 ≤ k := by exact_mod_cast hd
  have h3 : 8*((k:ℝ)+1) ≤ 16*(k:ℝ) := by
    linarith [show (5000:ℝ) ≤ k by exact_mod_cast hk]
  have h4 := mul_le_mul_of_nonneg_left (h1.trans h3)
    (by positivity : 0 ≤ (lossC:ℝ)^2*(D:ℝ)^2)
  have h5 := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg k : (0:ℝ) ≤ k)
  have h6 : ((lossC:ℝ) * ((n:ℝ)/n.totient) * D)^2 ≤ (k:ℝ)^2 := by linarith only [h4,h5]
  exact le_of_sq_le_sq h6 (by positivity)

lemma log_floor {k H : ℕ} (hk : 5000 ≤ k) (hh : 2^(k/100) ≤ H) :
    (k:ℝ)+1 ≤ 256*Real.log (H:ℝ) := by
  have h1 := Real.log_le_log (by positivity : (0:ℝ) < (2:ℝ)^(k/100))
    (by exact_mod_cast hh : (2:ℝ)^(k/100) ≤ H)
  rw [Real.log_pow] at h1
  have h2 : (k:ℝ)+1 ≤ 128*((k/100:ℕ):ℝ) := by exact_mod_cast (show k+1 ≤ 128*(k/100) by omega)
  nlinarith [Real.log_two_gt_d9, Nat.cast_nonneg (α:=ℝ) (k/100)]

#print axioms ratio_budget
#print axioms span_estimates


lemma loss_estimate {A B E C Y Z T J F U W : ℝ}
    (hA : 0 < A) (hE : 0 ≤ E) (hT : 0 ≤ T) (hJ : 0 ≤ J)
    (hF : 0 ≤ F) (hC : A ≤ 256*C) (hY : A ≤ 256*Y)
    (hw : W ≤ 256*A^3*J) (hU : U ≤ 3*F*W)
    (hb : (16528*3*256^4)*E*F ≤ B)
    (he : T*C^2*Y ≤ 16528*E*U) (hZ : Z = B*J) : T ≤ Z := by
  apply le_of_mul_le_mul_right _ (by positivity : 0 < A^3)
  calc
    _ = T * (A^2*A) := by ring
    _ ≤ T*((256*C)^2*(256*Y)) := mul_le_mul_of_nonneg_left
      (mul_le_mul (pow_le_pow_left₀ hA.le hC 2) hY hA.le (sq_nonneg _)) hT
    _ = 256^3*(T*C^2*Y) := by ring
    _ ≤ 256^3*(16528*E*(3*F*(256*A^3*J))) := by
      refine mul_le_mul_of_nonneg_left (he.trans ?_) (by norm_num)
      exact mul_le_mul_of_nonneg_left
        (hU.trans (mul_le_mul_of_nonneg_left hw (by positivity))) (by positivity)
    _ = (16528*3*256^4)*E*F*(J*A^3) := by ring
    _ ≤ B*(J*A^3) := mul_le_mul_of_nonneg_right hb (by positivity)
    _ = _ := by rw [hZ]; ring


def cutoff (k t : ℕ) := 2^(k/2+1-t)

lemma cut_info {k t : ℕ} (hk : 5000 ≤ k) (ht : t ≤ k/72) :
    2^t * cutoff k t = ceilingRoot k ∧
    6*width k ≤ (cutoff k t)^2 := by
  unfold cutoff ceilingRoot
  refine ⟨by rw [← pow_add,show t + (k/2+1-t) = k/2+1 by omega],?_⟩
  have hw : width k ≤ 2^(17*(k/18)) := le_trans (Nat.div_le_self _ _)
    (le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)) (window_range (by omega : 2200 ≤ k)).2.1)
  calc
    _ ≤ 2^3*2^(17*(k/18)) := Nat.mul_le_mul (by decide) hw
    _ ≤ _ := by
      rw [← pow_add,← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)

theorem layer :
    ∃ K : ℕ, 5000 ≤ K ∧ ∀ k ≥ K, ∀ n : ℕ, 2^k ≤ n → n < 2*2^k → Even n →
      ∀ t R, 0 < R → R ≤ ceilingRoot k → 6*width k ≤ R^2 →
      (lossC:ℝ) * ((n:ℝ)/n.totient) * (2*t:ℕ) ≤ k →
      ∀ L (T : Finset ℕ),
      (∀ p ∈ T, Shadow R n L (width k) p ∧ (n-p).minFac ≤ 2*R) →
      t*T.card ≤ limit k := by
  obtain ⟨X,hX,hs⟩ := shadow_bound
  refine ⟨max 5000 (100*X),le_max_left _ _,?_⟩
  intro k hk n hn hu he t R hr0 hr h3 hd L T hT
  have hk' : 5000 ≤ k := by omega
  obtain ⟨hl,hR,hW,hU,_⟩ := span_estimates hk' hr hr0 h3
  have hX' : X ≤ spanLen k R :=
    le_trans ((show X ≤ k/100 by omega).trans (Nat.lt_two_pow_self).le) hl
  have ht := hs (spanLen k R) R (2*R) n L (width k)
    hX' hR hW (lt_of_lt_of_le (by positivity) hn) he T hT
  have hbudget := hd
  unfold lossC at hbudget
  push_cast at hbudget
  have hwt : (width k:ℝ) ≤ 256*((k:ℝ)+1)^3*3^(k/3-2) := by
    exact_mod_cast (widths hk').2.1
  have hut : (spanLen k R:ℝ)*((2*R:ℕ):ℝ) ≤ 3*2*(width k:ℝ) := by
    exact_mod_cast hU
  have hres : (t:ℝ)*(T.card:ℝ) ≤ (limit k:ℝ) :=
    loss_estimate (B:=(k:ℝ)) (E:=(t:ℝ)*((n:ℝ)/n.totient))
      (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
      (log_floor hk' hl) (log_floor hk' (hl.trans hR)) hwt hut
      (by linarith only [hbudget]) (by
        linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg t : (0:ℝ) ≤ t)])
      (by simp [limit])
  exact_mod_cast hres
#print axioms layer


theorem cutoff_loss :
    ∃ K : ℕ, 5000 ≤ K ∧ ∀ k ≥ K, ∀ n : ℕ, 2^k ≤ n → n < 2*2^k → Even n →
      ∀ t, 0 < t → t ≤ k/72 → (lossC:ℝ) * ((n:ℝ)/n.totient) * (2*t:ℕ) ≤ k →
      ∀ L, ceilingRoot k < L → ∀ T : Finset ℕ,
      (∀ p ∈ T, Shadow (cutoff k t) n L (width k) p) → T.card ≤ limit k := by
  obtain ⟨K,hK,hl⟩ := layer
  refine ⟨K,hK,?_⟩
  intro k hk n hn hu he t ht ht' hb L hL T hT
  let R := cutoff k t
  have hr : 0 < R := by unfold R cutoff; positivity
  have hinfo := cut_info (hK.trans hk) ht'
  have haux : ∀ j ≤ t, ∀ V : Finset ℕ, V ⊆ T →
      (∀ p ∈ V, (n-p).minFac ≤ 2^j*R) → t*V.card ≤ j*limit k := by
    intro j
    induction j with
    | zero =>
      intro _ V hv hs
      have hem : V = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro p hp
        have hh := hs p hp
        simp only [pow_zero,one_mul] at hh
        obtain ⟨_,_,_,_,hp2,hrough,_⟩ := hT p (hv hp)
        exact hrough _ (Nat.minFac_prime (by omega)) hh (Nat.minFac_dvd _)
      simp [hem]
    | succ j ih =>
      intro hj V hv hs
      let B := 2^j*R
      have hB : 0 < B := by unfold B; positivity
      have hlo : R ≤ B := Nat.le_mul_of_pos_left _ (by positivity)
      have hhi : B ≤ ceilingRoot k :=
        (Nat.mul_le_mul_right R (Nat.pow_le_pow_right (by decide) (by omega : j ≤ t))).trans_eq hinfo.1
      let V₀ := V.filter (fun p => (n-p).minFac ≤ B)
      let V₁ := V.filter (fun p => ¬(n-p).minFac ≤ B)
      have h0 := ih (by omega) V₀ (fun _ hp => hv (mem_filter.mp hp).1)
        (fun _ hp => (mem_filter.mp hp).2)
      have h1 : t*V₁.card ≤ limit k := by
        refine hl k hk n hn hu he t B hB hhi
          (hinfo.2.trans (Nat.pow_le_pow_left hlo 2)) hb L V₁ ?_
        intro p hp
        obtain ⟨hp,hg⟩ := mem_filter.mp hp
        obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := hT p (hv hp)
        have hh := hs p hp
        rw [pow_succ',mul_assoc] at hh
        have hlow : B < p := by omega
        refine ⟨⟨h1,h2,hlow,h4,h5,?_,h7⟩,hh⟩
        intro d hd hdB hdq
        exact hg ((Nat.minFac_le_of_dvd hd.two_le hdq).trans hdB)
      have heq : V₀.card + V₁.card = V.card := card_filter_add_card_filter_not _
      rw [← heq,mul_add,Nat.succ_mul]
      exact Nat.add_le_add h0 h1
  have hlast : t*T.card ≤ t*limit k := by
    refine haux t le_rfl T (Subset.rfl) ?_
    intro p hp
    rw [show 2^t*R=ceilingRoot k from hinfo.1]
    exact (Nat.mem_primesLE.mp (mem_filter.mp
      (root_info (hu.le.trans (ceiling_ge k)) (hT p hp))).1).1
  exact le_of_mul_le_mul_left hlast ht
#print axioms cutoff_loss


noncomputable def trial (k n L R : ℕ) :=
  (Ico L (L+width k)).filter fun p => p.Prime ∧ Rough R (n-p)

def FitsWindow (k L : ℕ) : Prop :=
  2*(k/3)*width k+k ≤ L ∧ k+2*(k/3)*(L+width k) ≤ 2^k

lemma trial_info {k n L R p : ℕ} (hk : 5000 ≤ k) (hn : 2^k ≤ n)
    (hf : FitsWindow k L) (hr : R ≤ ceilingRoot k) (hp : p ∈ trial k n L R) :
    5 ≤ p ∧ p < 2^k/2 ∧ R < p ∧ p+2 ≤ n := by
  have h0 := (widths hk).1
  have h1 : ceilingRoot k ≤ width k := (Nat.le_mul_of_pos_right _ (by positivity)).trans h0
  have h2 : 2*width k ≤ 2*(k/3)*width k :=
    Nat.mul_le_mul_right _ (by omega)
  have h3 : 2*(L+width k) ≤ 2*(k/3)*(L+width k) :=
    Nat.mul_le_mul_right _ (by omega)
  obtain ⟨h4,h5⟩ := mem_Ico.mp (mem_filter.mp hp).1
  obtain ⟨h6,h7⟩ := hf
  omega

theorem cutoff_supply :
    ∃ K : ℕ, 5000 ≤ K ∧ ∀ k ≥ K, ∀ n : ℕ, 2^k ≤ n → n < 2*2^k → Even n →
      ∀ t, 0 < t → t ≤ k/72 → (lossC:ℝ) * ((n:ℝ)/n.totient) * (2*t:ℕ) ≤ k →
      let R := cutoff k t
      ∀ L, FitsWindow k L →
        (trial k n L R).card ≤ (band k n 0 L (width k)).card + limit k ∧
        (2*limit k < (trial k n L R).card →
          Inside k n L (width k) ∧ target k n) := by
  obtain ⟨K,hK,hb⟩ := cutoff_loss
  refine ⟨K,hK,?_⟩
  intro k hk n hn hu he t ht ht' hd R L hf
  have hr : R ≤ ceilingRoot k := by
    unfold R cutoff ceilingRoot
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hL : ceilingRoot k < L := by
    have hs := (widths (hK.trans hk)).1
    have hw : ceilingRoot k ≤ width k := (Nat.le_mul_of_pos_right _ (by positivity)).trans hs
    have hv : width k ≤ 2*(k/3)*width k := Nat.le_mul_of_pos_left _ (by omega)
    have := hf.1
    omega
  let S := trial k n L R
  let G := band k n 0 L (width k)
  let T := S \ G
  have ht : T.card ≤ limit k := by
    refine hb k hk n hn hu he t ht ht' hd L hL T ?_
    intro p hp
    obtain ⟨hp,hg⟩ := mem_sdiff.mp hp
    obtain ⟨h5,hpN,hrp,hpn⟩ := trial_info (hK.trans hk) hn hf hr hp
    obtain ⟨hi,hpp,hpr⟩ := mem_filter.mp hp
    obtain ⟨hl,hu'⟩ := mem_Ico.mp hi
    refine ⟨hl,hu',hrp,hpp,hpn,hpr,?_⟩
    intro hq
    exact hg (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hpN,h5,hpp,hq⟩,by simpa using And.intro hl hu'⟩)
  have hsub : S ⊆ G ∪ T := by
    intro p hp
    by_cases hg : p ∈ G
    · exact mem_union_left _ hg
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hp,hg⟩)
  have h : S.card ≤ G.card + limit k :=
    (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left ht _))
  refine ⟨h,?_⟩
  intro hcnt
  change 2*limit k < S.card at hcnt
  have hi := inside_band (by omega) hn hf.1 hf.2 (show limit k < G.card by omega)
  exact ⟨hi,original hi⟩

#print axioms cutoff_supply



theorem uniform_trial :
    ∃ K : ℕ, 5000 ≤ K ∧ ∀ k ≥ K, ∀ t : ℕ, 0 < t → t ≤ k/72 →
      (lossC:ℝ) * (4*(1+8*Real.log k)) * (2*t:ℕ) ≤ k →
      ∀ n, 2^k ≤ n → n < 2*2^k → Even n →
      ∀ L, FitsWindow k L →
        (trial k n L (cutoff k t)).card ≤ (band k n 0 L (width k)).card + limit k ∧
        (2*limit k < (trial k n L (cutoff k t)).card →
          Inside k n L (width k) ∧ target k n) := by
  obtain ⟨K,hK,hs⟩ := cutoff_supply
  refine ⟨K,hK,?_⟩
  intro k hk t ht ht' hb n hn hu he
  have hh := ratio_log (by omega : 2 ≤ k) (lt_of_lt_of_le (by positivity) hn) hu
  exact hs k hk n hn hu he t ht ht'
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by positivity :
      (0:ℝ) ≤ lossC)) (by positivity : (0:ℝ) ≤ (2*t:ℕ))).trans hb)

noncomputable def covered (n R : ℕ) (P : Finset ℕ) :=
  P.filter (fun p => ∃ q : ℕ, Nat.Prime q ∧ q ≤ R ∧ q ∣ n-p)

theorem obstruction :
    ∃ K : ℕ, 5000 ≤ K ∧ ∀ k ≥ K, ∃ L P, Patch k L P ∧
      ∀ t : ℕ, 0 < t → t ≤ k/72 →
      (lossC:ℝ) * (4*(1+8*Real.log k)) * (2*t:ℕ) ≤ k →
      ∀ n, 2^k ≤ n → n < 2*2^k → Even n → ¬target k n →
      P.card ≤ (covered n (cutoff k t) P).card + 2*limit k ∧
      (∀ A, FitsWindow k A → (trial k n A (cutoff k t)).card ≤ 2*limit k) := by
  obtain ⟨K,hK,hs⟩ := uniform_trial
  refine ⟨K,hK,?_⟩
  intro k hk
  obtain ⟨L,P,h⟩ := fixed_patch (by omega : 2200 ≤ k)
  refine ⟨L,P,h,?_⟩
  intro t ht ht' hb n hn hu he hf
  have hall : ∀ A, FitsWindow k A → (trial k n A (cutoff k t)).card ≤ 2*limit k := by
    intro A hA
    by_contra! h'
    exact hf (((hs k hk t ht ht' hb n hn hu he A hA).2 h').2)
  refine ⟨?_,hall⟩
  have hsub : P ⊆ covered n (cutoff k t) P ∪ trial k n L (cutoff k t) := by
    intro p hp
    by_cases hc : p ∈ covered n (cutoff k t) P
    · exact mem_union_left _ hc
    · have hpr := Nat.prime_of_mem_primesLE (mem_sdiff.mp (h.small hp)).1
      refine mem_union_right _ (mem_filter.mpr ⟨mem_Ico.mpr (h.span p hp),hpr,?_⟩)
      intro q hq hqt hd
      exact hc (mem_filter.mpr ⟨hp,q,hq,hqt,hd⟩)
  exact (card_le_card hsub).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left (hall L ⟨h.low,h.cap⟩) _))

#print axioms uniform_trial
#print axioms obstruction


end GN53.Packets
