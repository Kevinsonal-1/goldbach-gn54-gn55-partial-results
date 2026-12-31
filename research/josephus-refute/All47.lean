import Mathlib
open Nat Finset
namespace All47
theorem local_weight (t d : ℕ) :
    12*t/d + t/d ≤ 1 + 6*t/d + 4*t/d + 3*t/d := by
  have aux (j : ℕ) : 12*t/d/j = 12*t/j/d := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm d j]
  have h1 := aux 12
  have h2 := aux 2
  have h3 := aux 3
  have h4 := aux 4
  rw [show 12*t/12=t by omega] at h1
  rw [show 12*t/2=6*t by omega] at h2
  rw [show 12*t/3=4*t by omega] at h3
  rw [show 12*t/4=3*t by omega] at h4
  generalize 12*t/d = x at *
  omega

theorem ratio (t : ℕ) :
    (12*t)! * t ! ≤ lcmUpto (12*t) * (6*t)! * (4*t)! * (3*t)! := by
  have hpos := lcmUpto_pos (12*t)
  apply Nat.le_of_dvd (by positivity)
  rw [← factorization_prime_le_iff_dvd (by positivity) (by positivity)]
  intro p hp
  let b := Nat.log p (12*t)+1
  have hh (a : ℕ) (ha : a ≤ 12*t) : Nat.log p a < b :=
    Nat.lt_succ_of_le (Nat.log_mono_right ha)
  have hl := lcmUpto_ne_zero (12*t)
  rw [Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (a:=lcmUpto (12*t) * (6*t)! * (4*t)!) (by positivity) (by positivity),
      Nat.factorization_mul (a:=lcmUpto (12*t) * (6*t)!) (by positivity) (by positivity),
      Nat.factorization_mul hl (by positivity)]
  simp only [Finsupp.add_apply, factorization_lcmUpto _ hp,
    factorization_factorial hp (hh (12*t) le_rfl),factorization_factorial hp (hh t (by omega)),
    factorization_factorial hp (hh (6*t) (by omega)),factorization_factorial hp (hh (4*t) (by omega)),
    factorization_factorial hp (hh (3*t) (by omega))]
  have h := sum_le_sum (s:=Ico 1 b) (fun i _ => local_weight t (p^i))
  simp only [sum_add_distrib,sum_const,smul_eq_mul,mul_one,Nat.card_Ico] at h
  exact h

theorem split_choose (m n a b : ℕ) :
    m.choose a * n.choose b ≤ (m+n).choose (a+b) := by
  rw [add_choose_eq]
  exact single_le_sum (f:=fun ij : ℕ × ℕ => m.choose ij.1 * n.choose ij.2)
    (fun _ _ => Nat.zero_le _) (mem_antidiagonal.mpr (rfl : a+b=a+b) : (a,b) ∈ antidiagonal (a+b))

theorem blocks (b : ℕ) : 5^(6*b) ≤ (3*(6*b)).choose (6*b) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [mul_add,mul_one,mul_add,pow_add]
    exact (Nat.mul_le_mul ih (by decide : 5^6 ≤ (3*6 : ℕ).choose 6)).trans (split_choose _ _ _ _)

theorem improved (t : ℕ) :
    (12*t).choose (6*t) * (3*t).choose t ≤ lcmUpto (12*t) := by
  have h1 := add_choose_mul_factorial_mul_factorial (6*t) (6*t)
  have h2 := add_choose_mul_factorial_mul_factorial (4*t) (2*t)
  have h3 := add_choose_mul_factorial_mul_factorial (2*t) t
  have h4 := split_choose (3*t) (3*t) t t
  rw [show 6*t+6*t=12*t by omega] at h1
  rw [show 4*t+2*t=6*t by omega] at h2
  rw [show 2*t+t=3*t by omega] at h3
  rw [show 3*t+3*t=6*t by omega,show t+t=2*t by omega] at h4
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (6*t)! * (4*t)! * (3*t)!)
  calc
    _ = (12*t).choose (6*t) * (6*t)! * (((3*t).choose t * (3*t).choose t) * (4*t)! * (2*t)!) * t ! := by
      rw [← h3]
      ring
    _ ≤ (12*t).choose (6*t) * (6*t)! * ((6*t).choose (2*t) * (4*t)! * (2*t)!) * t ! := by gcongr
    _ = (12*t)! * t ! := by rw [h2,h1]
    _ ≤ _ := by simpa only [mul_assoc] using ratio t


theorem raised (b : ℕ) (hb : 0 < b) :
    2^(171*b) ≤ (6*(12*b))*lcmUpto (12*(12*b)) := by
  have h1 := four_pow_lt_mul_centralBinom (6*(12*b)) (by omega)
  rw [centralBinom_eq_two_mul_choose,show 2*(6*(12*b))=12*(12*b) by omega] at h1
  have h2 := blocks (2*b)
  rw [show 6*(2*b)=12*b by omega] at h2
  have h3 : 2^(27*b) ≤ 5^(12*b) := by
    rw [show 27*b=9*(3*b) by omega,show 12*b=4*(3*b) by omega,pow_mul 2 9 (3*b),pow_mul 5 4 (3*b)]
    exact Nat.pow_le_pow_left (by decide : 2^9 ≤ 5^4) _
  rw [show 171*b=2*(6*(12*b))+27*b by omega,pow_add,pow_mul]
  refine (Nat.mul_le_mul h1.le (h3.trans h2)).trans ?_
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (improved _)

theorem lower_pi (b y : ℕ) (hb : 0 < b) (hcap : 12*(12*b) ≤ 2^y) :
    171*b ≤ y + (12*(12*b)).primeCounting * y := by
  have hx := raised b hb
  have hpos := lcmUpto_pos (12*(12*b))
  have hlog := Real.log_le_log (by positivity : (0:ℝ)<(2:ℝ)^(171*b))
    (show (2:ℝ)^(171*b) ≤ ((6*(12*b) : ℕ):ℝ) * ((lcmUpto (12*(12*b)) : ℕ):ℝ)
     by exact_mod_cast hx)
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
      ← Chebyshev.psi_eq_log_lcmUpto] at hlog
  have hu : Real.log ((12*(12*b):ℕ):ℝ) ≤ (y:ℝ)*Real.log 2 := by
    have h := Real.log_le_log (by positivity : (0:ℝ)<((12*(12*b):ℕ):ℝ))
      (show ((12*(12*b):ℕ):ℝ) ≤ (2:ℝ)^y by exact_mod_cast hcap)
    rw [Real.log_pow] at h
    exact h
  have hv := Real.log_le_log (by positivity : (0:ℝ)<((6*(12*b):ℕ):ℝ))
      (show ((6*(12*b):ℕ):ℝ) ≤ ((12*(12*b):ℕ):ℝ) by exact_mod_cast (by omega : 6*(12*b)≤12*(12*b)))
  have hpsi := Chebyshev.psi_le_primeCounting_mul_log (12*(12*b))
  have h := hlog.trans (add_le_add (hv.trans hu) (hpsi.trans (mul_le_mul_of_nonneg_left hu (by positivity))))
  rw [← mul_assoc, ← add_mul] at h
  have hle := le_of_mul_le_mul_right h (Real.log_pos (by norm_num : (1:ℝ)<2))
  exact_mod_cast hle

theorem count : 49^3 < Nat.primeCounting (2^21) := by
  have h := lower_pi 14563 21 (by decide) (by decide)
  have hm := Nat.monotone_primeCounting (by decide : 12*(12*14563) ≤ 2^21)
  omega


theorem poly (u : ℕ) :
    (22+2*u) + (54+5*u)^3 * (22+2*u) < 171*(29126*4^u) := by
  induction u with
  | zero => norm_num
  | succ u ih =>
    rw [pow_succ 4 u]
    have h := Nat.mul_lt_mul_of_pos_right ih (by decide : 0<4)
    nlinarith [show 0 ≤ u^2 by positivity,show 0 ≤ u^3 by positivity,show 0 ≤ u^4 by positivity]

theorem high (u : ℕ) :
    (54+5*u)^3 < Nat.primeCounting (2^(22+2*u)) := by
  have hc : 12*(12*(29126*4^u)) ≤ 2^(22+2*u) := by
    rw [pow_add,pow_mul]
    simpa only [mul_assoc,show (2:ℕ)^2=4 by rfl] using
      Nat.mul_le_mul_right (4^u) (by decide : 12*(12*29126) ≤ 2^22)
  have hp := lower_pi (29126*4^u) (22+2*u) (by positivity) hc
  by_contra! h
  have he := Nat.mul_le_mul_right (22+2*u) ((Nat.monotone_primeCounting hc).trans h)
  have hh := poly u
  omega

def cutoff (k : ℕ) := 2^((2*(k+1)+4)/5)

theorem many {k : ℕ} (hk : 47 ≤ k) : k^3 < Nat.primeCounting (2*cutoff k) := by
  have aux (d : ℕ) (hd : d ≤ (2*(k+1)+4)/5) :
      2^(d+1) ≤ 2*cutoff k := by
    rw [pow_succ,mul_comm 2]
    exact Nat.mul_le_mul_right 2 (Nat.pow_le_pow_right (by decide) hd)
  by_cases h : k ≤ 49
  · exact (Nat.pow_le_pow_left h 3).trans_lt
      (count.trans_le (Nat.monotone_primeCounting (aux 20 (by omega))))
  · let u := (k-50)/5
    have hk' : k ≤ 54+5*u := by unfold u;omega
    have hd := aux (21+2*u) (by unfold u;omega)
    rw [show 21+2*u+1=22+2*u by omega] at hd
    exact (Nat.pow_le_pow_left hk' 3).trans_lt
      ((high u).trans_le (Nat.monotone_primeCounting hd))

theorem seat_range {k v : ℕ} (hk : 47 ≤ k) (hv : v < k^3) :
    Nat.nth Nat.Prime (v+1) ≤ 2*cutoff k := by
  by_contra! h
  have h1 := Nat.monotone_primeCounting' (show 2*cutoff k+1 ≤ Nat.nth Nat.Prime (v+1) from h)
  rw [← Nat.primeCounting_eq_primeCounting'_succ, Nat.primeCounting'_nth_eq] at h1
  have h3 := many hk
  omega

#print axioms seat_range

noncomputable def value (v : ℕ) := Nat.nth Nat.Prime (v+1)

theorem singleton_from_47 {k n p : ℕ} (hk : 47 ≤ k)
    (hpp : Nat.Prime p) (hp : cutoff k < p) (V : Finset ℕ) (hV : V ⊆ range (k^3)) (t : ℕ → ℕ) :
    ((V.filter fun v => value v % p = n % p).image t).card ≤ 1 := by
  have hpos : 1 < cutoff k := by
    unfold cutoff
    exact Nat.one_lt_pow (by omega) (by decide)
  have limits (v : ℕ) (hv : v ∈ V) :
      3 ≤ value v ∧ value v ≤ 2*cutoff k ∧ value v % 2 = 1 := by
    have hx : v+1+2 ≤ value v := Nat.add_two_le_nth_prime _
    have hy : (value v).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
    exact ⟨by omega,seat_range hk (mem_range.mp (hV hv)),hy.eq_two_or_odd.resolve_left (by omega)⟩
  apply card_image_le.trans
  apply Finset.card_le_one.mpr
  intro a ha b hb
  obtain ⟨ha,hea⟩ := mem_filter.mp ha
  obtain ⟨hb,heb⟩ := mem_filter.mp hb
  obtain ⟨la,ua,oa⟩ := limits a ha
  obtain ⟨lb,ub,ob⟩ := limits b hb
  have hc : Nat.Coprime 2 p := by
    exact (Nat.coprime_primes Nat.prime_two hpp).mpr (by omega)
  have he : value a ≡ value b [MOD 2*p] :=
    (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨oa.trans ob.symm,hea.trans heb.symm⟩
  have eq := he.eq_of_lt_of_lt (by omega) (by omega)
  have ha' := congrArg Nat.primeCounting' eq
  unfold value at ha'
  rw [Nat.primeCounting'_nth_eq,Nat.primeCounting'_nth_eq] at ha'
  omega

#print axioms singleton_from_47
end All47
