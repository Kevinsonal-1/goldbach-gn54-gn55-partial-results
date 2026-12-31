import All47
namespace Twin
open All47

theorem cofactor {z p q x : ℕ} (hp : z < p) (hq : 2 ≤ q)
    (hf : z < x.minFac) (hx : x < z^3) (he : x = p*q) : q.Prime := by
  by_contra h
  have hd : q ∣ x := ⟨p, by rw [he,mul_comm]⟩
  have hq' := Nat.minFac_prime (by omega : q ≠ 1)
  have hm := Nat.minFac_le_of_dvd hq'.two_le ((Nat.minFac_dvd _).trans hd)
  have hu := Nat.minFac_sq_le_self (by omega : 0 < q) h
  have hsq : z^2 ≤ q := (Nat.pow_le_pow_left (hf.le.trans hm) 2).trans hu
  have hh := Nat.mul_le_mul hp.le hsq
  rw [← pow_succ',← he] at hh
  exact (not_le_of_gt hx) hh

theorem bound45 {k i : ℕ} (hk : 45 ≤ k) (hi : i < k^3) : value i ≤ 4*cutoff k := by
  by_cases h : 47 ≤ k
  · have h1 : value i ≤ 2*cutoff k := seat_range h hi
    omega
  · have hx := Nat.monotone_primeCounting' (b:=value i) (a:=2^21+1)
    have hb : value i ≤ 2^21 := by
      by_contra! ht
      have hy := hx ht
      unfold value at hy
      rw [← Nat.primeCounting_eq_primeCounting'_succ,Nat.primeCounting'_nth_eq] at hy
      have := count
      have := Nat.pow_le_pow_left (show k ≤ 49 by omega) 3
      omega
    have hz : 2^19 ≤ cutoff k := Nat.pow_le_pow_right (by decide) (by omega)
    omega

theorem rem3 {a : ℕ} (ha : a.Prime) (h : 3 < a) : a%3 ≠ 0 := by
  intro hz
  rcases (Nat.dvd_prime ha).mp (Nat.dvd_of_mod_eq_zero hz) with h'|h' <;> omega

/-- Two distinct struck labels must come from twin prime quotients.
When 3 does not divide n, the lower label is forced to equal 3. -/
theorem forced {n k p i j q r : ℕ} (hk : 45 ≤ k) (hj : j < k^3)
    (hp : cutoff k < p) (hp' : p.Prime) (hr : p ≤ r) (hQ : q.Prime) (hR : r.Prime)
    (hij : value i < value j) (hi : n = value i + p*q) (hj' : n = value j + p*r) :
    value j = value i + 2*p ∧ q = r+2 ∧
      (n%3 ≠ 0 → value i = 3 ∧ value j = 2*p+3 ∧ n%3=p%3) := by
  have hz : 2^19 ≤ cutoff k := Nat.pow_le_pow_right (by decide) (by omega)
  have hu := bound45 hk hj
  have hgt : r < q := by
    by_contra! h
    have := Nat.mul_le_mul_left p h
    omega
  have hqo := hQ.eq_two_or_odd.resolve_left (by omega)
  have hro := hR.eq_two_or_odd.resolve_left (by omega)
  have eq : q = r+2 := by
    by_contra hn
    have h := Nat.mul_le_mul_left p (show r+4 ≤ q by omega)
    rw [mul_add,mul_comm p 4] at h
    omega
  have e : value j = value i + 2*p := by
    rw [eq,mul_add,mul_comm p 2] at hi
    omega
  refine ⟨e,eq,?_⟩
  intro hn
  have h3 : 3 ≤ value i := (by
    have hx : i+1+2 ≤ value i := Nat.add_two_le_nth_prime _
    omega)
  have hq3 := rem3 hQ (by omega)
  have hr3 := rem3 hR (by omega)
  have hp3 := rem3 hp' (by omega)
  have hf : q%3 = 1 := by omega
  have he := congrArg (fun x : ℕ => x%3) hi
  change n%3 = (value i + p*q)%3 at he
  rw [Nat.add_mod,Nat.mul_mod,hf,mul_one,Nat.mod_mod] at he
  have hi3 : (value i).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  have hj3 : (value j).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  have hm := rem3 hj3 (by omega)
  by_cases hx : value i = 3
  · exact ⟨hx,by omega,by omega⟩
  · have hi0 := rem3 hi3 (by omega)
    rw [e,Nat.add_mod,Nat.mul_mod] at hm
    have cp : p%3=1 ∨ p%3=2 := by omega
    have ci : value i%3=1 ∨ value i%3=2 := by omega
    rcases cp with cp|cp <;> rcases ci with ci|ci <;> rw [cp,ci] at he hm <;> norm_num at he hm <;> omega

#print axioms cofactor
#print axioms forced
end Twin

