import Size11
import Hits11
import OrigBV11
namespace GN53.Packets.Slice.Front
open Real Finset Barycenter.BV Chen
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000

def X (k n : ℕ) := orig k n (level k)
def main (k n z : ℕ) := mass0 (X k n) z

lemma valid_row {k n : ℕ} (he : Even n) (z : ℕ) : Mild (X k n) z.primesLE := by
  have h₀ := Nat.mod_eq_zero_of_dvd (even_iff_two_dvd.mp he)
  exact works h₀ h₀ (Or.inr rfl) _ _ _ _

lemma singleton (k n : ℕ) : simple (X k n).B := Dynamic.Rich.single n

lemma main_lower {k n z : ℕ} (he : Even n) (hz : 16 ≤ z) :
    (len k:ℝ) ≤ (24*log z)*main k n z := by
  have hl : 0 < log z := log_pos (by exact_mod_cast (show 1<z by omega))
  have hf := strong_floor (X:=X k n) (singleton k n) hz (valid_row he z).1
  rw [div_le_iff₀ (by positivity)] at hf
  change (len k:ℝ) ≤ (24*log z)*((((5*len k:ℕ):ℝ)-((4*len k:ℕ):ℝ)) /
    (Nat.totient 1:ℝ) * gain (X k n) z.primesLE)
  rw [Nat.totient_one,Nat.cast_one,div_one]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg (α:=ℝ) (len k))]

lemma factors {k n z : ℕ} (hk : 10000000000 ≤ k) (hn : 2^k ≤ n) (hu : n < 2*2^k)
    (he : Even n) (cut : ∀ l : ℕ, l ≤ z ↔ l^8 < n) :
    0 ≤ main k n z ∧
    (len k:ℝ)*log n ≤ 128*((k:ℝ)+1)^2*main k n z ∧
    log n*(n*(1/(z:ℝ))) ≤ main k n z/10000 := by
  obtain ⟨hz,hzu⟩ := z_bounds hk hn hu cut
  have hx : 16 ≤ z := le_trans (by norm_num : 16 ≤ 10^8)
    ((Nat.le_mul_of_pos_right (10^8) (by positivity : 0 < (k+1)^3)).trans hz)
  have hm := main_lower (k:=k) he hx
  obtain ⟨hd,hh,h₁⟩ := size_nat hk hn hu
  obtain ⟨hl,hl',_⟩ := logs hk hn hu
  have hr : Ready (X k n) := input (by omega : 4*len k ≤ 5*len k) _ _
  have hpos : 0 ≤ main k n z := positive _ hr (valid_row (k:=k) he z).1 1
  have hln : log z ≤ (k:ℝ)+1 :=
    (log_le_log (by exact_mod_cast (show 0<z by omega))
      (by exact_mod_cast (show z ≤ n by omega) : (z:ℝ) ≤ n)).trans hl'
  have h₂ : (len k:ℝ) ≤ 24*((k:ℝ)+1)*main k n z := by
    linarith only [hm,mul_le_mul_of_nonneg_right hln hpos]
  have hh' := mul_le_mul h₂ hl' hl.le (by positivity)
  have hroom : (len k:ℝ)*log n ≤ 24*((k:ℝ)+1)^2*main k n z := by linarith only [hh']
  refine ⟨hpos,by linarith only [hroom,mul_nonneg (sq_nonneg ((k:ℝ)+1)) hpos],?_⟩
  have h₃ : (n:ℝ) ≤ 128*((k:ℝ)+1)*len k := by exact_mod_cast h₁
  have h₄ : 10^8*((k:ℝ)+1)^3 ≤ z := by exact_mod_cast hz
  have hz' : (0:ℝ)<z := by exact_mod_cast (show 0<z by omega)
  rw [←mul_div_assoc,mul_one,←mul_div_assoc,div_le_div_iff₀ hz' (by norm_num)]
  linarith only [mul_le_mul_of_nonneg_left h₃ hl.le,
    mul_le_mul_of_nonneg_left hroom (by positivity : (0:ℝ) ≤ k+1),
    mul_le_mul_of_nonneg_right h₄ hpos,
    mul_nonneg (by positivity : (0:ℝ) ≤ ((k:ℝ)+1)^3) hpos]

lemma local_rate {k n i : ℕ} (hp : i.Prime) (hi : 100001 < i) :
    rate (X k n) i ≤ 100001/100000*(1/(i:ℝ)) := by
  have h₁ : (100001:ℝ) < i := by exact_mod_cast hi
  have h₂ : (i.totient:ℝ) = (i:ℝ)-1 := by rw [Nat.totient_prime hp,Nat.cast_sub hp.pos,Nat.cast_one]
  have h₃ : (((X k n).B i).card:ℝ) ≤ 1 := by exact_mod_cast singleton k n i
  rw [rate,h₂,← mul_div_assoc,mul_one,div_le_div_iff₀ (by linarith) (by linarith)]
  linarith [mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg (α:=ℝ) i)]

#print axioms factors
#print axioms local_rate
end
end GN53.Packets.Slice.Front
