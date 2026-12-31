import Bands
/- Uses Chen.all_blocks from ../knapsack-chen/Bands.lean, with Core9 only.
   Count all prime powers of primes at most n/2. The diagonal in second
   includes repeated tests, so squares and cubes need no error estimate. -/
namespace GN53.Packets.Moments
open Finset Radial Chen
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000

def test (n p a : ℕ) :=
  ((range 3).filter fun j => p ≡ n [MOD a^(j+1)]).card

def mass (n p : ℕ) := ∑ a ∈ (n/2).primesLE, test n p a
def first (n : ℕ) (A : Finset ℕ) :=
  ∑ a ∈ (n/2).primesLE, ∑ p ∈ A, test n p a
def second (n : ℕ) (A : Finset ℕ) :=
  ∑ a ∈ (n/2).primesLE, ∑ c ∈ (n/2).primesLE, ∑ p ∈ A, test n p a * test n p c
def pool (k n : ℕ) :=
  (Ioc (4*len k) (4*len k+len k)).filter fun p =>
    p.Prime ∧ (n-p).primeFactorsList.length ≤ 3

lemma test_count {n p a : ℕ} (ha : a.Prime) (hp : p<n)
    (hs : (n-p).primeFactorsList.length ≤ 3) :
    test n p a = (n-p).primeFactorsList.count a := by
  have hl := (List.count_le_length (l:=(n-p).primeFactorsList) (a:=a)).trans hs
  unfold test
  rw [show ((range 3).filter fun j => p ≡ n [MOD a^(j+1)]) =
      range ((n-p).primeFactorsList.count a) by
    ext j
    simp only [mem_filter,mem_range,Nat.modEq_iff_dvd' hp.le,
      ha.pow_dvd_iff_le_factorization (by omega : n-p ≠ 0),← Nat.primeFactorsList_count_eq]
    omega,card_range]

lemma all_small {n p : ℕ} (hp : p<n) (hbad : ¬(n-p).Prime) :
    (n-p).primeFactors ⊆ (n/2).primesLE := by
  intro a ha
  obtain ⟨hpr,⟨u,he⟩,_⟩ := Nat.mem_primeFactors.mp ha
  have hh : 2 ≤ u := by
    by_contra! h
    interval_cases u
    · simp at he; omega
    rw [mul_one] at he
    exact hbad (he.symm ▸ hpr)
  have := Nat.mul_le_mul_left a hh
  exact Nat.mem_primesLE.mpr ⟨by omega,hpr⟩

lemma classify {n p : ℕ} (hp : n/2 < n-p) (hgt : 1 < n-p)
    (hs : (n-p).primeFactorsList.length ≤ 3) :
    ((n-p).Prime ∧ mass n p = 0) ∨ (¬(n-p).Prime ∧ (mass n p = 2 ∨ mass n p = 3)) := by
  have hm : mass n p = ∑ a∈(n/2).primesLE, (n-p).primeFactorsList.count a :=
    sum_congr rfl fun a ha => test_count (Nat.mem_primesLE.mp ha).2 (by omega) hs
  by_cases h : (n-p).Prime
  · refine Or.inl ⟨h,hm.trans (sum_eq_zero ?_)⟩
    intro a ha
    have hne : a ≠ n-p := by have := (Nat.mem_primesLE.mp ha).1; omega
    rw [Nat.primeFactorsList_prime h]
    simp [Ne.symm hne]
  have he : mass n p = (n-p).primeFactorsList.length := by
    rw [hm,← List.sum_toFinset_count_eq_length]
    symm
    apply sum_subset (show (n-p).primeFactorsList.toFinset ⊆ (n/2).primesLE from
      all_small (by omega) h)
    intro a _ ha
    exact List.count_eq_zero_of_not_mem (fun h => ha (List.mem_toFinset.mpr h))
  have hpos : 0 < (n-p).primeFactorsList.length :=
    List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil _).mpr hgt)
  have hne : (n-p).primeFactorsList.length ≠ 1 := by
    intro h1
    obtain ⟨a,ha⟩ := List.length_eq_one_iff.mp h1
    have hp' : a.Prime := Nat.prime_of_mem_primeFactorsList (n:=n-p) (by rw [ha]; simp)
    have hh := Nat.prod_primeFactorsList (show n-p ≠ 0 by omega)
    rw [ha,List.prod_singleton] at hh
    exact h (hh ▸ hp')
  exact Or.inr ⟨h,by omega⟩

lemma expand_second (n : ℕ) (A : Finset ℕ) :
    second n A = ∑ p∈A, mass n p * mass n p := by
  unfold second mass
  simp_rw [sum_mul,mul_sum]
  rw [sum_comm (s:=A)]
  exact sum_congr rfl fun _ _ => sum_comm

theorem exact_duals {k n : ℕ} (hk : 20 ≤ k) (hn : 2^k ≤ n) :
    second n (pool k n) + 6*(pool k n).card =
      5*first n (pool k n) + 6*(duals n (4*len k) (len k)).card := by
  let A := pool k n
  have htot := (all_scale hk).2
  have hle := Nat.mul_le_mul_right (len k) (show 16 ≤ 16*(k+1) by omega)
  have hlo := (growth hk)
  have hf : ∀ p∈A, mass n p*mass n p+6 =
      5*mass n p + if (n-p).Prime then 6 else 0 := by
    intro p hp
    obtain ⟨hi,_,hs⟩ := mem_filter.mp hp
    have := (mem_Ioc.mp hi).2
    rcases classify (by omega : n/2 < n-p) (by omega) hs with ⟨h,h₀⟩|⟨h,h₁|h₁⟩ <;>
      norm_num [*]
  have hd : A.filter (fun p => (n-p).Prime) = duals n (4*len k) (len k) := by
    ext p
    simp only [A,pool,duals,mem_filter]
    constructor
    · rintro ⟨⟨hi,hpr,_⟩,hq⟩
      exact ⟨hi,hpr,hq⟩
    rintro ⟨hi,hpr,hq⟩
    exact ⟨⟨hi,hpr,by rw [Nat.primeFactorsList_prime hq]; simp⟩,hq⟩
  have hh := sum_congr (s₁:=A) rfl hf
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,hd,← mul_sum] at hh
  simp only [sum_const,smul_eq_mul] at hh
  rw [expand_second,first,sum_comm (s:= (n/2).primesLE)]
  simpa only [A,mass,mul_comm] using hh

theorem sufficient {k n : ℕ} (hk : 20 ≤ k) (hn : 2^k ≤ n)
    (h : 5*first n (pool k n) + 6*((k/6+1)*limit k) <
       second n (pool k n) + 6*(pool k n).card) : target k n := by
  apply all_blocks hk hn
  rw [exact_duals hk hn] at h
  omega

theorem variance_ceiling {k n : ℕ} (hk : 20 ≤ k) (hn : 2^k ≤ n) (hf : ¬target k n) :
    let M := (pool k n).card
    let F := first n (pool k n)
    let J := second n (pool k n)
    4*M*J ≤ 4*F^2 + M^2 + 24*M*((k/6+1)*limit k) := by
  let M := (pool k n).card
  let F := first n (pool k n)
  let J := second n (pool k n)
  have h : J + 6*M ≤ 5*F + 6*((k/6+1)*limit k) :=
    le_of_not_gt fun h => hf (sufficient hk hn h)
  have h₁ := Nat.mul_le_mul_left (4*M) h
  have h₂ : 20*F*M ≤ 4*F^2 + 25*M^2 := by
    have hh := sq_nonneg (2*(F:ℤ)-5*M)
    have hb : 20*(F:ℤ)*M ≤ 4*(F:ℤ)^2+25*(M:ℤ)^2 := by linarith only [hh]
    exact_mod_cast hb
  change 4*M*J ≤ 4*F^2 + M^2 + 24*M*((k/6+1)*limit k)
  linarith only [h₁,h₂]

#print axioms variance_ceiling
#print axioms classify
#print axioms exact_duals
#print axioms sufficient
end
end GN53.Packets.Moments

