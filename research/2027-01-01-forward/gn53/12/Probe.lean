import Excess
-- Vaughan identity and coefficient bounds from the local ANT port, Apache-2.0.
open Finset Filter Real GN53.Packets GN53.Packets.Slice GN53.Packets.Slice.Front
open AnalyticNumberTheory.ExponentialSums
open scoped Classical ArithmeticFunction.Moebius ArithmeticFunction.zeta ArithmeticFunction.vonMangoldt
noncomputable section
namespace GN53.ChenProbe
set_option maxHeartbeats 2100000

def blocks (k n : ℕ) := ((range n) ×ˢ (range n)).filter (fun x =>
  1 < x.1 ∧ (∀ r : ℕ, r.Prime → r ∣ x.1 → n ≤ r^8) ∧
  x.2.Prime ∧ n^7 ≤ x.2^24 ∧ 4*len k < n-x.1*x.2 ∧ n-x.1*x.2 ≤ 5*len k)

def rest (n : ℕ) (x : ℕ × ℕ) := n-x.1*x.2
def price (n a : ℕ) : ℝ := 2 + (if light n a then 1 else 0)
def evalSum (k n : ℕ) (F : ℕ → ℝ) :=
  ∑ x ∈ blocks k n, price n x.1 * F (rest n x)

def first (U V m : ℕ) : ℝ :=
  ∑ d ∈ m.divisors, (moebiusTrunc U d * log (m/d:ℕ) - vaughanTypeICoeff U V d)

def second (U V m : ℕ) : ℝ :=
  ∑ z ∈ m.divisorsAntidiagonal with U < z.1 ∧ V < z.2,
    vaughanTypeIICoeff U z.1 * Λ z.2

lemma short {U V d : ℕ} (hv : 1 ≤ V) (hd : U*V < d) :
    moebiusTrunc U d = 0 ∧ vaughanTypeICoeff U V d = 0 := by
  have hh := (Nat.le_mul_of_pos_right U hv).trans_lt hd
  exact ⟨by simp [hh.not_ge],vaughanTypeICoeff_eq_zero_of_gt hd⟩

lemma partition {U V m : ℕ} (hm : V < m) :
    Λ m = first U V m + second U V m := by
  have hi : (moebiusTrunc U * ArithmeticFunction.log) m -
      (vaughanTypeICoeff U V * (ζ : ArithmeticFunction ℝ)) m = first U V m := by
    rw [ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal
      (f:=fun d e => moebiusTrunc U d * ArithmeticFunction.log e),
      ArithmeticFunction.coe_mul_zeta_apply,first,sum_sub_distrib]
    simp only [ArithmeticFunction.log_apply]
  have hii : (vaughanTypeIICoeff U * vonMangoldtTail V) m = second U V m := by
    rw [ArithmeticFunction.mul_apply,second,sum_filter]
    apply sum_congr rfl
    intro z _
    by_cases hu : U < z.1
    · by_cases hv : V < z.2 <;> simp [hu,hv]
    simp [vaughanTypeIICoeff_eq_zero_of_le (not_lt.mp hu)]
  have h := congrArg (fun f : ArithmeticFunction ℝ => f m) (vaughan_arithmetic_identity U V)
  change Λ m = vonMangoldtTrunc V m + (moebiusTrunc U * ArithmeticFunction.log) m -
    (vaughanTypeICoeff U V * (ζ : ArithmeticFunction ℝ)) m +
    (vaughanTypeIICoeff U * vonMangoldtTail V) m at h
  simp only [vonMangoldtTrunc_apply,
    ite_eq_right hm.not_ge,zero_add] at h
  rw [hi,hii] at h
  exact h

lemma sum_id {k n U V : ℕ} (hv : V ≤ 4*len k) :
    evalSum k n (fun m => Λ m) = evalSum k n (first U V) + evalSum k n (second U V) := by
  rw [evalSum,evalSum,evalSum,←sum_add_distrib]
  apply sum_congr rfl
  intro x hx
  have hh : V < rest n x := hv.trans_lt (mem_filter.mp hx).2.2.2.2.2.1
  rw [←mul_add,partition hh]

lemma bigger (n a : ℕ) : 0 ≤ price n a := by unfold price;split <;> norm_num

lemma major (k n : ℕ) : log (4*len k:ℕ) * H k n ≤ evalSum k n (fun m => Λ m) := by
  have sub : rows k n ⊆ blocks k n := by
    intro x hx
    obtain ⟨hx,ha,hr,hb,hg,hl,hu,_⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx,ha,hr,hb,hg,hl,hu⟩
  have hp : ∑ x ∈ rows k n, price n x.1 = (H k n:ℝ) := by
    simp only [price,sum_add_distrib,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
    unfold H shortRows
    push_cast
    ring
  rw [←hp,mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=fun x => price n x.1 * Λ (rest n x))
    sub (fun x _ _ => mul_nonneg (bigger _ _) ArithmeticFunction.vonMangoldt_nonneg))
  apply sum_le_sum
  intro x hx
  obtain ⟨_,_,_,_,_,hl,_,hp⟩ := mem_filter.mp hx
  change (rest n x).Prime at hp
  rw [ArithmeticFunction.vonMangoldt_apply_prime hp,mul_comm]
  apply mul_le_mul_of_nonneg_left _ (bigger _ _)
  by_cases he : 4*len k = 0
  · rw [he,Nat.cast_zero,log_zero]
    exact log_nonneg (by exact_mod_cast hp.pos)
  exact log_le_log (by exact_mod_cast Nat.pos_of_ne_zero he) (Nat.cast_le.mpr hl.le)

def splitAt (k : ℕ) := 2^(249*k/1000)

lemma levels {k : ℕ} (hk : 10000000000 ≤ k) :
    1 < splitAt k ∧ splitAt k ≤ 4*len k ∧ splitAt k*splitAt k ≤ level k := by
  unfold splitAt level
  have h : 2^(249*k/1000) ≤ len k := (Nat.pow_le_pow_right (by decide)
    (by unfold ix; omega : 249*k/1000 ≤ k-ix k)).trans (low_window hk)
  refine ⟨one_lt_pow₀ (by decide) (by omega),by omega,?_⟩
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem pressure :
    ∀ᶠ k : ℕ in atTop, ∀ n z : ℕ, 2^k ≤ n → n < 2*2^k → Even n →
    (∀ l : ℕ, l ≤ z ↔ l^8<n) → ¬ GN53.target k n →
    2545/1000*main k n z <
      evalSum k n (first (splitAt k) (splitAt k)) +
      evalSum k n (second (splitAt k) (splitAt k)) := by
  filter_upwards [excess,eventually_ge_atTop (10000000000:ℕ)] with k h hk n z hn hu he hz hf
  have hc := h n z hn hu he hz hf
  have hg := (logs hk hn hu).2.2.1
  have hv := major k n
  have hh : 0 ≤ main k n z := by
    unfold main Barycenter.BV.mass0
    exact Barycenter.BV.positive _ (Barycenter.BV.input (by omega) _ _)
      (valid_row he z).1 1
  rw [←sum_id (levels hk).2.1]
  linarith only [hc,hh,hv,mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg (α:=ℝ) (H k n))]

theorem tails_pressure :
    ∀ᶠ k : ℕ in atTop, ∀ n z : ℕ, 2^k ≤ n → n < 2*2^k → Even n →
    (∀ l : ℕ, l ≤ z ↔ l^8<n) → ¬ GN53.target k n →
    evalSum k n (first (splitAt k) (splitAt k)) ≤ 251/100*main k n z →
    35/1000*main k n z < evalSum k n (second (splitAt k) (splitAt k)) := by
  filter_upwards [pressure] with k h n z hn hu he hz hf hi
  linarith only [h n z hn hu he hz hf,hi]

lemma no_prime {U V m : ℕ} (hu : 1 ≤ U) (hv : 1 ≤ V) (hp : m.Prime) :
    second U V m = 0 := by
  refine sum_eq_zero fun z hz => ?_
  obtain ⟨hz,h₁,h₂⟩ := mem_filter.mp hz
  have he := (Nat.mem_divisorsAntidiagonal.mp hz).1
  rw [←he] at hp
  have hd : z.1 ∣ z.1*z.2 := dvd_mul_right _ _
  rcases (Nat.dvd_prime hp).mp hd with h|h
  · omega
  have h₃ : z.2 = 1 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < z.1)
    (by rw [mul_one];exact h.symm)
  omega

#print axioms tails_pressure
#print axioms no_prime
#print axioms partition
#print axioms sum_id
#print axioms levels
#print axioms pressure
end GN53.ChenProbe

