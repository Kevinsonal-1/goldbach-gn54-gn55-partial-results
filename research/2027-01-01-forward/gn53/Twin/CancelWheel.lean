import Singular
import Convert11

namespace GN53.Slots
open Finset Real Packets Packets.Slice.Front Barycenter.BV
noncomputable section
set_option maxHeartbeats 1800000

lemma rate_identity (k n : ℕ) {l : ℕ} (hl : Nat.Prime l) :
    1-rate (X k n) l = localRate n l := by
  have h0 : third n n l = 0 := by
    unfold third
    rw [Nat.add_sub_of_le (Nat.mod_lt _ hl.pos).le,Nat.mod_self]
  change 1-((roots n n l).card:ℝ)/(l.totient:ℝ) = _
  rw [Nat.totient_prime hl,Nat.cast_sub hl.pos,Nat.cast_one]
  unfold localRate roots
  rw [h0]
  split
  · rename_i hd
    simp [Nat.mod_eq_zero_of_dvd hd]
  · rename_i hd
    have hne : n%l ≠ 0 := mt Nat.dvd_of_mod_eq_zero hd
    have hx : ({n%l,n%l,0}:Finset ℕ).erase 0 = {n%l} := by
      ext p
      simp
      grind
    rw [hx]
    simp

lemma actual_gain (k n z : ℕ) : gain (X k n) z.primesLE = localGain n z.primesLE :=
  prod_congr rfl (fun _ hi => rate_identity k n (Nat.mem_primesLE.mp hi).2)

lemma actual_main (k n z : ℕ) :
    main k n z = (len k:ℝ)*localGain n z.primesLE := by
  change ((((5*len k:ℕ):ℝ)-((4*len k:ℕ):ℝ)) /
    (Nat.totient 1:ℝ) * gain (X k n) z.primesLE) = _
  rw [actual_gain,Nat.totient_one,Nat.cast_one,div_one]
  push_cast
  ring

lemma local_mono {n l : ℕ} (he : Even n) (hl : Nat.Prime l) :
    localRate 2 l ≤ localRate n l := by
  unfold localRate
  by_cases h : l ∣ 2
  · have hn := h.trans (even_iff_two_dvd.mp he)
    simp [h,hn]
  rw [ite_eq_right h]
  split
  · have ht : (2:ℝ) ≤ l := by exact_mod_cast hl.two_le
    exact sub_le_self _ (div_nonneg (by norm_num) (by linarith))
  · exact le_rfl

-- Exact cancellation of every factor at l | m. Only the unshared primes
-- in z.primesLE are compared with the reference input 2.
theorem cancel_wheel {k n z m : ℕ} (he : Even n) (hm : m ≤ z) :
    ((admiss n m).card:ℝ)*main k 2 z ≤ ((admiss 2 m).card:ℝ)*main k n z := by
  let S := m.primeFactors
  let T := z.primesLE \ S
  have hs : S ⊆ z.primesLE := by
    intro p hp
    obtain ⟨hl,hd,hm'⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd (by omega) hd).trans hm,hl⟩
  have hp : ∀ l ∈ T, Nat.Prime l := fun _ hi =>
    (Nat.mem_primesLE.mp (mem_sdiff.mp hi).1).2
  have ht : localGain 2 T ≤ localGain n T := prod_le_prod₀
    (fun l hl => local_nonneg 2 (hp _ hl)) (fun l hl => local_mono he (hp _ hl))
  have expand (v : ℕ) : localGain v z.primesLE = localGain v T*localGain v S := by
    unfold localGain T
    exact (prod_sdiff hs).symm
  have hpos (v : ℕ) : 0 ≤ localGain v S :=
    prod_nonneg fun _ hi => local_nonneg v (Nat.prime_of_mem_primeFactors hi)
  rw [admiss_eq,admiss_eq,actual_main,actual_main,expand,expand]
  have hx := mul_le_mul_of_nonneg_left ht
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) m.totient)
      (Nat.cast_nonneg (len k))) (mul_nonneg (hpos n) (hpos 2)))
  unfold S at *
  linarith only [hx]

#print axioms cancel_wheel
end
end GN53.Slots

