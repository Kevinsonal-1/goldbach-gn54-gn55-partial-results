import Mathlib

set_option autoImplicit false
namespace Chord
/-- A possible major-arc centre has denominator q with 4 ∤ q.
Replacing an odd q by 2q puts both cases over twice an odd number. -/
lemma half_odd_center (a : ℤ) {q : ℕ} (hq : 0 < q) (h4 : ¬ 4 ∣ q) :
    ∃ b : ℕ, 0 < b ∧ b ≤ q ∧ Odd b ∧ ∃ u : ℤ, (a:ℝ)/q = (u:ℝ)/(2*b) := by
  by_cases h : 2 ∣ q
  · obtain ⟨b,rfl⟩ := h
    refine ⟨b,by omega,by omega,Nat.odd_iff.mpr (by omega),a,?_⟩
    push_cast
    rfl
  · refine ⟨q,hq,le_rfl,Nat.odd_iff.mpr (by omega),2*a,?_⟩
    push_cast
    field_simp

lemma shift_integer {h b d k : ℕ} (hh : 0 < h) (hm : h < 2^k)
    (hb : Odd b) (hd : Odd d) (u w : ℤ) :
    (h:ℤ) * ((b:ℤ)*d) + (2:ℤ)^k * (u*d-w*b) ≠ 0 := by
  intro he
  have ht : (2:ℤ)^k ∣ (h:ℤ) * ((b:ℤ)*d) := by
    use -(u*d-w*b)
    linear_combination he
  have hn : (2:ℕ)^k ∣ h * (b*d) := by exact_mod_cast ht
  have hc : Nat.Coprime (2^k) (b*d) := (hb.mul hd).coprime_two_left.pow_left k
  exact hm.not_ge (Nat.le_of_dvd hh (hc.dvd_of_dvd_mul_right hn))

lemma shift_gap {h k q r : ℕ} (hh : 0 < h) (hm : h < 2^k)
    (hq : 0 < q) (hr : 0 < r) (hq4 : ¬4 ∣ q) (hr4 : ¬4 ∣ r) (a c : ℤ) :
    1 / (2*(2:ℝ)^k*q*r) ≤ |(a:ℝ)/q + (h:ℝ)/(2*2^k) - (c:ℝ)/r| := by
  obtain ⟨b,hb,hbq,hbo,u,hu⟩ := half_odd_center a hq hq4
  obtain ⟨d,hd,hdr,hdo,w,hw⟩ := half_odd_center c hr hr4
  rw [hu,hw]
  apply le_trans (show 1 / (2*(2:ℝ)^k*q*r) ≤ 1 / (2*(2:ℝ)^k*b*d) by gcongr)
  have hn : (1:ℝ) ≤ |(h:ℝ) * ((b:ℝ)*d) + (2:ℝ)^k * (u*d-w*b)| := by
    exact_mod_cast Int.one_le_abs (shift_integer hh hm hbo hdo u w)
  have hm' : 0 < 2*(2:ℝ)^k*b*d := by positivity
  rw [div_le_iff₀ hm', ← abs_of_pos hm', ← abs_mul]
  convert hn using 2
  field_simp
  ring

end Chord
#print axioms Chord.shift_gap

