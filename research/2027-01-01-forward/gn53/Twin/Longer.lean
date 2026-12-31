import Singular
import Strong
namespace GN53.Slots
open Finset Packets
set_option maxHeartbeats 1600000

def longer (k q : ℕ) := slots k + Nat.log 3 q

lemma longer_bounds {k q : ℕ} (hk : 2200 ≤ k) (hq : 1 ≤ q) (hmax : q ≤ height k^2) :
    2 ≤ longer k q ∧ longer k q ≤ k ∧ 3^(longer k q)*factor k ≤ 2^k*q := by
  obtain ⟨hl,_,hc,_⟩ := slots_bounds hk
  have hu := Nat.pow_log_le_self 3 (show q ≠ 0 by omega)
  have ht : 3^(longer k q)*factor k ≤ 2^k*q := by
    unfold longer
    rw [pow_add,mul_right_comm]
    exact Nat.mul_le_mul hc hu
  have hh : height k ≤ k :=
    (Nat.div_le_self _ _).trans ((Nat.log_le_self _ _).trans (Nat.log_le_self _ _))
  have hf : q ≤ factor k := by
    unfold factor
    exact hmax.trans ((Nat.pow_le_pow_left (hh.trans (Nat.le_succ k)) 2).trans
      ((Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 4)).trans
        (Nat.le_mul_of_pos_left _ (by decide))))
  have hx := ht.trans (Nat.mul_le_mul_left _ hf)
  have hpow : 3^(longer k q) ≤ 3^k :=
    (le_of_mul_le_mul_right hx (by unfold factor; positivity)).trans
      (Nat.pow_le_pow_left (by decide) _)
  exact ⟨by unfold longer; omega,le_of_not_gt (fun h => hpow.not_gt
    (Nat.pow_lt_pow_right (by decide) h)),ht⟩

theorem longer_count {k q R c u : ℕ} (hk : 2200 ≤ k)
    (hq : 1 ≤ q) (hmax : q ≤ height k^2) (hc : 0 < c)
    (h : R*u*q*len k ≤ 256*k*(k+1)^2*c) :
    R*(u*(3^(longer k q)-1)) < c := by
  obtain ⟨_,_,hn⟩ := longer_bounds hk hq hmax
  have ht := hn.trans (Nat.mul_le_mul_right q (sizes hk).2.2)
  have h1 := Nat.mul_le_mul_left (R*u) ht
  have h2 := Nat.mul_le_mul_left (64*(k+1)) h
  have h3 : R*(u*(3^(longer k q)-1)) ≤ R*(u*3^(longer k q)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  refine h3.trans_lt ?_
  unfold factor at h1
  by_contra! hle
  linarith only [h1,h2,Nat.mul_le_mul_left (16384*(k+1)^4) hle,show 0 < (k+1)^3*c by positivity]

-- The n-dependent divisor loss is used only for the prime-pair estimate.
def overlap (k n : ℕ) := n.gcd (modulus k)
def credit (k n : ℕ) := max (height k)
    (height k^2*(overlap k n).totient / (4*overlap k n))

lemma credit_bounds {k : ℕ} (hk : 2200 ≤ k) (n : ℕ) :
    1 ≤ credit k n ∧ credit k n ≤ height k^2 ∧
    (admiss n (modulus k)).card * credit k n ≤ 4*k := by
  have h1 := Nat.le_log_of_pow_le (by decide : 1<2) (show 2^4 ≤ k by omega)
  have h2 := Nat.le_log_of_pow_le (by decide : 1<2) (show 2^2 ≤ Nat.log 2 k by omega)
  have hh : 1 ≤ height k := by unfold height; omega
  obtain ⟨hm,_,hu⟩ := sparse_units hk
  have hm0 : 0 < modulus k := by omega
  have ho : 0 < overlap k n := Nat.gcd_pos_of_pos_right _ hm0
  have hf : 0 < 4*overlap k n := by positivity
  unfold credit
  refine ⟨le_max_of_le_left hh,max_le (Nat.le_self_pow (by decide) _) ?_,?_⟩
  · apply le_of_mul_le_mul_right _ hf
    exact (Nat.div_mul_le_self _ _).trans (Nat.mul_le_mul_left _
      ((Nat.totient_le _).trans (by omega)))
  rw [mul_max_of_nonneg _ _ (Nat.zero_le _)]
  refine max_le ?_ ?_
  · have hl : (admiss n (modulus k)).card ≤ (modulus k).totient := by
      have hr : localGain n (modulus k).primeFactors ≤ 1 := by
        unfold localGain
        refine Finset.prod_le_one₀ (fun p hp => local_nonneg n (Nat.prime_of_mem_primeFactors hp)) ?_
        intro p hp
        have hpr : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        unfold localRate
        split
        · exact le_rfl
        · exact sub_le_self _ (div_nonneg (by norm_num) (by linarith))
      apply Nat.cast_le (α:=ℝ) |>.mp
      rw [admiss_eq]
      exact mul_le_of_le_one_right (by positivity) hr
    rw [mul_comm]
    exact (Nat.mul_le_mul_left _ hl).trans hu
  · apply le_of_mul_le_mul_right _ hf
    rw [mul_assoc]
    refine (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)).trans ?_
    unfold overlap
    linarith only [collision_count hk n]
#print axioms longer_count
#print axioms credit_bounds
end GN53.Slots





