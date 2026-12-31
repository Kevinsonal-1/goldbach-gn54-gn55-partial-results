import Mathlib
namespace GN54ParityEdge

/- The two explicit products use primes in (256,675] and (256,512].
The table of step labels and the prime enumeration are separately replayed. -/
def allM : ℕ := 257*263*269*271*277*281*283*293*307*311*313*317*331*337*347*349*353*359*367*373*379*383*389*397*401*409*419*421*431*433*439*443*449*457*461*463*467*479*487*491*499*503*509*521*523*541*547*557*563*569*571*577*587*593*599*601*607*613*617*619*631*641*643*647*653*659*661*673
def bandM : ℕ := 257*263*269*271*277*281*283*293*307*311*313*317*331*337*347*349*353*359*367*373*379*383*389*397*401*409*419*421*431*433*439*443*449*457*461*463*467*479*487*491*499*503*509
def blockX : ℕ := ((456720-29669)*(456720-1667))*((456720-8291)*(456720-39383))*((456720-44939)*(456720-16451))*((456720-5237)*(456720-45767))*((456720-55829)*(456720-57331))*((456720-2131)*(456720-51481))*((456720-14107)*(456720-17891))*((456720-49681)*(456720-31333))*((456720-35933)*(456720-56767))*((456720-11383)*(456720-35323))*((456720-37897)*(456720-44683))*((456720-26113)*(456720-42853))*((456720-32987)*(456720-18671))*((456720-4297)*(456720-48761))*((456720-56893)*(456720-14437))*((456720-36637)*(456720-40961))*((456720-16519)*(456720-1493))
def G : ℕ := 509^4*503*499^2*491^6*487^2*479^2

set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

theorem single :
    Nat.gcd (allM^2) ((456720-29669)*(456720-1667)) = 509 ∧
    Nat.gcd (allM^2) ((456720-8291)*(456720-39383)) = 509 ∧
    Nat.gcd (allM^2) ((456720-44939)*(456720-16451)) = 509 ∧
    Nat.gcd (allM^2) ((456720-5237)*(456720-45767)) = 509 ∧
    Nat.gcd (allM^2) ((456720-55829)*(456720-57331)) = 503 ∧
    Nat.gcd (allM^2) ((456720-2131)*(456720-51481)) = 499 ∧
    Nat.gcd (allM^2) ((456720-14107)*(456720-17891)) = 499 ∧
    Nat.gcd (allM^2) ((456720-49681)*(456720-31333)) = 491 ∧
    Nat.gcd (allM^2) ((456720-35933)*(456720-56767)) = 491 ∧
    Nat.gcd (allM^2) ((456720-11383)*(456720-35323)) = 491 ∧
    Nat.gcd (allM^2) ((456720-37897)*(456720-44683)) = 491 ∧
    Nat.gcd (allM^2) ((456720-26113)*(456720-42853)) = 491 ∧
    Nat.gcd (allM^2) ((456720-32987)*(456720-18671)) = 491 ∧
    Nat.gcd (allM^2) ((456720-4297)*(456720-48761)) = 487 ∧
    Nat.gcd (allM^2) ((456720-56893)*(456720-14437)) = 487 ∧
    Nat.gcd (allM^2) ((456720-36637)*(456720-40961)) = 479 ∧
    Nat.gcd (allM^2) ((456720-16519)*(456720-1493)) = 479 := by
  decide +kernel

theorem block :
    Nat.gcd (bandM^34) blockX = G ∧ Nat.gcd (allM^34) blockX = G ∧
    257^19 ≤ G ∧ G < 257^20 ∧ (19:ℕ)%2 = 17%2 := by
  decide +kernel

theorem price : Nat.log 257 (Nat.gcd (bandM^34) blockX) = 19 := by
  rw [block.1]
  have hl : 19 ≤ Nat.log 257 G := Nat.le_log_of_pow_le (by decide) block.2.2.1
  have hu : Nat.log 257 G < 20 := by
    by_contra! h
    have h1 : 257^20 ≤ G := (Nat.pow_le_pow_right (by decide : 0 < (257:ℕ)) h).trans
       (Nat.pow_log_le_self 257 (by decide +kernel : G ≠ 0))
    exact (not_lt_of_ge h1) block.2.2.2.1
  omega

theorem strict_sum {J : Finset ℕ} {t d : ℕ → ℕ} {a : ℕ}
    (ha : ∀ j ∈ J, a ≤ j)
    (hl : ∀ j ∈ J, t j ≤ d j)
    (hh : ∀ j ∈ J, (2^j+1)^(d j) ≤ (2^(j+1))^(t j)) :
    a*((∑ j ∈ J, d j)-(∑ j ∈ J, t j)) +
      (J.filter (fun j => 0 < t j)).card ≤ ∑ j ∈ J, t j := by
  have one (j : ℕ) (hj : j ∈ J) :
      a*d j + (if 0 < t j then 1 else 0) ≤ a*t j + t j := by
    have h1 := hl j hj
    by_cases hz : d j = 0
    · have : t j = 0 := by omega
      simp [hz,this]
    have hs : (2^j)^(d j) < (2^(j+1))^(t j) :=
      (Nat.pow_lt_pow_left (show 2^j < (2:ℕ)^j+1 by omega) hz).trans_le (hh j hj)
    rw [← pow_mul,← pow_mul] at hs
    have h : j*d j < (j+1)*t j := by
      by_contra! h
      exact (not_lt_of_ge (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) h)) hs
    rw [add_mul,one_mul] at h
    have hu := Nat.mul_le_mul_right (d j - t j) (ha j hj)
    rw [Nat.mul_sub,Nat.mul_sub] at hu
    have := Nat.mul_le_mul_left a h1
    split <;> omega
  have h := Finset.sum_le_sum one
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
      ← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one] at h
  have h2 := Nat.mul_le_mul_left a (Finset.sum_le_sum hl)
  rw [Nat.mul_sub]
  omega

#print axioms single
#print axioms block
#print axioms price
#print axioms strict_sum
end GN54ParityEdge
