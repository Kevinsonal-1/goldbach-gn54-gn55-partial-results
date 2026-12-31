import Star
import Conjectures.Goldbach.VaughanHighExactSplit

set_option autoImplicit false
noncomputable section
namespace Chord.Anchor
open Finset ArithmeticFunction
open scoped ArithmeticFunction
open Conjectures.Goldbach.VaughanHighExactSplit_aux

def first (U m : ℕ) :=
  (∑ e ∈ m.divisors.filter (fun e => e ≤ U),
    (moebius e : ℝ) * Real.log ((m / e : ℕ) : ℝ)) -
  (∑ e ∈ m.divisors.filter (fun e => e ≤ U),
    (moebius e : ℝ) * ∑ l ∈ (m / e).divisors.filter (fun l => l ≤ U), Λ l)

def second (U m : ℕ) :=
  ∑ a ∈ m.divisors.filter (fun a => U < m / a),
    (∑ e ∈ a.divisors.filter (fun e => U < e), (moebius e : ℝ)) * Λ (m / a)

theorem prime_second_zero {m U : ℕ} (hm : m.Prime) (hu : 1 ≤ U) : second U m = 0 := by
  apply sum_eq_zero
  intro a ha
  obtain ⟨ha1,ha2⟩ := mem_filter.mp ha
  rcases (Nat.dvd_prime hm).mp (Nat.dvd_of_mem_divisors ha1) with he|he
  · subst a
    rw [show (Nat.divisors 1).filter (fun e => U < e) = ∅ by
      ext e
      simp only [mem_filter,Nat.mem_divisors,Nat.dvd_one,notMem_empty,iff_false]
      omega, sum_empty,zero_mul]
  · rw [he,Nat.div_self hm.pos] at ha2
    omega

def central (d n : ℕ) (W : Finset (ℕ × ℕ)) :=
  (primes n).filter fun p => n ≤ 3*p ∧ 3*p ≤ 2*n ∧ address d p ∈ W

def pp (n p : ℕ) : ℝ := if (n-p).Prime then 0 else Λ (n-p)
def powerLoss (n : ℕ) := ∑ p ∈ range n, pp n p

theorem mangoldt_cap {d n : ℕ} (hn : 9 ≤ n) (W : Finset (ℕ × ℕ)) :
    (∑ p ∈ central d n W, Λ (n-p)) ≤
      (hits d n W:ℝ) * Real.log n + powerLoss n := by
  let P := central d n W
  have hs : P ⊆ range n := by
    intro p hp
    exact mem_range.mpr (mem_Ico.mp (mem_filter.mp (mem_filter.mp hp).1).1).2
  have hp : ∀ p ∈ range n, 0 ≤ pp n p := by
    intro p _
    unfold pp
    split
    · exact le_rfl
    · exact vonMangoldt_nonneg
  have ha : (P.filter (fun p => (n-p).Prime)).card ≤ hits d n W := by
    apply card_le_card
    intro p h
    obtain ⟨h1,h2⟩ := mem_filter.mp h
    obtain ⟨h3,h4,h5,h6⟩ := mem_filter.mp h1
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨h3,
      mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,h2⟩⟩,h6⟩
  calc
    _ ≤ ∑ p ∈ P, ((if (n-p).Prime then Real.log n else 0) + pp n p) := by
      apply sum_le_sum
      intro p h
      have hl := mem_range.mp (hs h)
      unfold pp
      split
      · rw [add_zero]
        exact vonMangoldt_le_log.trans (Real.log_le_log
          (by exact_mod_cast (show 0 < n-p by omega)) (by exact_mod_cast Nat.sub_le n p))
      · rw [zero_add]
    _ ≤ _ := by
      rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast ha)
        (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))))
        (sum_le_sum_of_subset_of_nonneg hs (fun p h _ => hp p h))

theorem decomposition {d n U : ℕ} (hu : 3*U < n) (W : Finset (ℕ × ℕ)) :
    (∑ p ∈ central d n W, Λ (n-p)) =
      (∑ p ∈ central d n W, first U (n-p)) +
      (∑ p ∈ central d n W, second U (n-p)) := by
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  have := (mem_filter.mp hp).2.2.1
  exact exact_split U (n-p) (by omega)

theorem bad_star {d n U : ℕ} (hn : 9 ≤ n) (hd : 2 ≤ d)
    (hu : 3*U < n) (hc : ¬Cuts d (labels n)) :
    ∃ t < 2*d, ∃ W ⊆ incident d t, W.card = d/2 ∧
      (∑ p ∈ central d n W, second U (n-p)) ≤
        budget d * Real.log n + powerLoss n - ∑ p ∈ central d n W, first U (n-p) := by
  obtain ⟨A,ha,hw⟩ := cuts_failure hd hc
  obtain ⟨t,ht,W,h1,h2,h3⟩ := ha.star hd
  refine ⟨t,ht,W,h1,h3,?_⟩
  have hb : (hits d n W:ℝ) ≤ budget d := by
    unfold budget
    exact_mod_cast (hits_mono h2).trans hw
  have h := mangoldt_cap (d := d) hn W
  rw [decomposition hu] at h
  have hlog := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega) : 1 ≤ (n:ℝ))
  linarith only [h,mul_le_mul_of_nonneg_right hb hlog]
#print axioms bad_star
#print axioms prime_second_zero


def term (d n : ℕ) (F : ℕ → ℝ) (z : ℕ × ℕ) :=
  ∑ p ∈ central d n {z}, F (n-p)

lemma over_cells (d n : ℕ) (W : Finset (ℕ × ℕ)) (F : ℕ → ℝ) :
    ∑ z ∈ W, term d n F z = ∑ p ∈ central d n W, F (n-p) := by
  unfold term central
  simp only [sum_filter,mem_singleton]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  by_cases h1 : n ≤ 3*p
  · by_cases h2 : 3*p ≤ 2*n
    · simp [h1,h2]
    · simp [h2]
  · simp [h1]

def negative (d n U t : ℕ) :=
  ∑ z ∈ incident d t, max 0 (-term d n (second U) z)

theorem negative_forced {d n U : ℕ} (hn : 9 ≤ n) (hd : 2 ≤ d)
    (hu : 3*U < n) (hc : ¬ Cuts d (labels n))
    {K : ℝ} (hI : ∀ z ∈ grid d, K ≤ term d n (first U) z) :
    ∃ t < 2*d, budget d * K - (budget d * Real.log n + powerLoss n) ≤ negative d n U t := by
  obtain ⟨t,ht,W,hw,hw',hs⟩ := bad_star hn hd hu hc
  rw [← over_cells,← over_cells] at hs
  have h1 : budget d * K ≤ ∑ z ∈ W, term d n (first U) z := by
    have hh := sum_le_sum (s := W) (f := fun _ => K) (g := term d n (first U))
      (fun z hz => hI z (mem_filter.mp (hw hz)).1)
    rw [sum_const,nsmul_eq_mul,hw'] at hh
    exact hh
  refine ⟨t,ht,?_⟩
  calc
    _ ≤ - ∑ z ∈ W, term d n (second U) z := by linarith only [hs,h1]
    _ = ∑ z ∈ W, -term d n (second U) z := (sum_neg_distrib ..).symm
    _ ≤ ∑ z ∈ W, max 0 (-term d n (second U) z) := sum_le_sum (fun _ _ => le_max_right _ _)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hw (fun _ _ _ => le_max_left _ _)

theorem original_of_balance (N₀ : ℕ)
    (hsmall : ∀ n : ℕ, 65536 ≤ n → n < N₀ → Even n → Cuts (dim n) (labels n))
    (hlarge : ∀ n : ℕ, 65536 ≤ n → N₀ ≤ n → Even n →
      ∃ (U : ℕ) (K : ℝ), 1 ≤ U ∧ 3*U < n ∧
        (∀ z ∈ grid (dim n), K ≤ term (dim n) n (first U) z) ∧
        ∀ t < 2*dim n, negative (dim n) n U t <
          budget (dim n) * K - (budget (dim n) * Real.log n + powerLoss n)) : Original := by
  apply original_iff_arithmetic.mpr
  intro n hn he
  by_cases hs : n < N₀
  · exact hsmall n hn hs he
  obtain ⟨U,K,_,hu,hI,hII⟩ := hlarge n hn (by omega) he
  by_contra hc
  have hd := dim_ge hn
  obtain ⟨t,ht,hbad⟩ := negative_forced (by omega : 9 ≤ n) (by omega : 2 ≤ dim n) hu hc hI
  exact (hII t ht).not_ge hbad
#print axioms original_of_balance



def coeffHigh (U a : ℕ) : ℝ :=
  ∑ e ∈ a.divisors.filter (fun e => U < e), (moebius e : ℝ)

def kernel (d n U : ℕ) (z : ℕ × ℕ) (a : ℕ) : ℝ :=
  ∑ p ∈ central d n {z}, if a ∣ n-p ∧ U < (n-p)/a then Λ ((n-p)/a) else 0

lemma high_zero {U a : ℕ} (ha : a ≤ U) : coeffHigh U a = 0 := by
  unfold coeffHigh
  have he : a.divisors.filter (fun e => U < e) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨he1,he2⟩ := mem_filter.mp he
    exact he2.not_ge ((Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp he1).2) (Nat.dvd_of_mem_divisors he1)).trans ha)
  rw [he,sum_empty]

lemma expand_second {n m : ℕ} (hm : 0 < m) (hn : m ≤ n) (U : ℕ) :
    second U m = ∑ a ∈ Icc (U+1) n,
      coeffHigh U a * (if a ∣ m ∧ U < m/a then Λ (m/a) else 0) := by
  let F := fun a : ℕ => coeffHigh U a * Λ (m/a)
  have he :
      (m.divisors.filter (fun a => U < m/a)).filter (fun a => U < a) =
      (Icc (U+1) n).filter (fun a => a ∣ m ∧ U < m/a) := by
    ext a
    simp only [mem_filter,Nat.mem_divisors,mem_Icc]
    constructor
    · rintro ⟨⟨⟨h,_⟩,h2⟩,h3⟩
      exact ⟨⟨h3,(Nat.le_of_dvd hm h).trans hn⟩,h,h2⟩
    · rintro ⟨⟨h1,_⟩,h,h2⟩
      exact ⟨⟨⟨h,hm.ne'⟩,h2⟩,h1⟩
  calc
    _ = ∑ a ∈ (m.divisors.filter (fun a => U < m/a)).filter (fun a => U < a), F a := by
      symm
      apply sum_subset (filter_subset _ _)
      intro a ha hnot
      have h : a ≤ U := le_of_not_gt (fun h => hnot (mem_filter.mpr ⟨ha,h⟩))
      unfold F
      rw [high_zero h,zero_mul]
    _ = _ := by simp only [he,F,sum_filter,mul_ite,mul_zero]

theorem grouped_second (d n U : ℕ) (z : ℕ × ℕ) :
    term d n (second U) z =
      ∑ a ∈ Icc (U+1) n, coeffHigh U a * kernel d n U z a := by
  unfold term kernel
  simp only [mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro p hp
  have h1 := (mem_Ico.mp (mem_filter.mp (mem_filter.mp hp).1).1).2
  exact expand_second (by omega : 0 < n-p) (Nat.sub_le _ _) U

def discrepancy (d n U : ℕ) (J : ℕ → ℝ) (z : ℕ × ℕ) :=
  ∑ a ∈ Icc (U+1) n, coeffHigh U a * (kernel d n U z a - J a)

theorem centered_bad {d n U : ℕ} (hn : 9 ≤ n) (hd : 2 ≤ d)
    (hu : 3*U < n) (hc : ¬ Cuts d (labels n)) {K : ℝ}
    (hI : ∀ z ∈ grid d, K ≤ term d n (first U) z)
    (J : ℕ → ℝ) :
    ∃ t < 2*d, ∃ W ⊆ incident d t, W.card = d/2 ∧
      (∑ z ∈ W, discrepancy d n U J z) ≤
        budget d * Real.log n + powerLoss n -
        budget d * (K + ∑ a ∈ Icc (U+1) n, coeffHigh U a * J a) := by
  obtain ⟨t,ht,W,hw,hw',hs⟩ := bad_star hn hd hu hc
  rw [← over_cells,← over_cells] at hs
  have hh := sum_le_sum (s := W) (f := fun _ => K) (g := term d n (first U))
    (fun z hz => hI z (mem_filter.mp (hw hz)).1)
  rw [sum_const,nsmul_eq_mul,hw'] at hh
  refine ⟨t,ht,W,hw,hw',?_⟩
  unfold discrepancy
  simp only [mul_sub,sum_sub_distrib,← grouped_second]
  rw [sum_const,nsmul_eq_mul,hw']
  unfold budget at hs ⊢
  linarith only [hs,hh]
#print axioms grouped_second
#print axioms centered_bad
end Chord.Anchor

