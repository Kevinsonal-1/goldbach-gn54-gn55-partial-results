import Cap13
namespace GN53.Sweep
open Real Finset Filter GN53.Packets GN53.Packets.Slice.Front GN53.ChenGrid
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {k n z a b : ℕ}

lemma split_mass (hk : 10000000000≤k) (hn : 2^k≤n) (hu : n<2*2^k) (he : Even n)
    (cut : ∀ l : ℕ, l ≤ z ↔ l^8<n) (hm : 0 < main k n z) :
    (len k:ℝ) ≤ 3*log n*main k n z ∧ 0<z := by
  have hz := (z_bounds hk hn hu cut).1
  have hx : 16 ≤ z := le_trans (by norm_num : 16 ≤ 10^8)
    ((Nat.le_mul_of_pos_right (10^8) (by positivity : 0 < (k+1)^3)).trans hz)
  have h₀ : 0<z := by omega
  have hl := log_le_log (by positivity : (0:ℝ)<(z:ℝ)^8)
    (by exact_mod_cast ((cut z).mp le_rfl).le : (z:ℝ)^8≤n)
  rw [log_pow,Nat.cast_ofNat] at hl
  exact ⟨by linarith only [main_lower (k:=k) he hx,mul_le_mul_of_nonneg_right hl hm.le],h₀⟩

lemma spread {c : ℕ × Bool} (hl : 0<log n) (hz : 0<z) (hm : 0 < main k n z)
    (cut : ∀ l : ℕ,l≤z ↔ l^8<n)
    (hs : (len k:ℝ) ≤ 3*log n*main k n z)
    (hu : ∀ a∈cof n,flow k n a ≤ 10001/10000*((len k:ℝ)/a))
    (hx : main k n z/800 < ∑ a∈hot k n z c,liftF k n z a) :
    1 < 2401*log n*harmonic (hot k n z c) ∧
    (z:ℝ) < 2401*log n*(hot k n z c).card := by
  let T := hot k n z c
  have hp : 0≤harmonic T := sum_nonneg fun _ _ => by positivity
  have h (a : ℕ) (ha : a∈T) :
      liftF k n z a ≤ (10001/10000*(len k:ℝ))*(1/(a:ℝ)) := by
    unfold liftF
    rw [show 10001/10000*(len k:ℝ)*(1/a)=10001/10000*((len k:ℝ)/a) by ring]
    exact (sub_le_self _ (by positivity)).trans (hu a (mem_filter.mp ha).1)
  have h₁ := hx.trans_le (sum_le_sum h)
  rw [←mul_sum] at h₁
  change main k n z/800 < 10001/10000*(len k:ℝ)*harmonic T at h₁
  have h₂ : 1 < 2401*log n*harmonic T := by
    apply lt_of_mul_lt_mul_left _ hm.le
    linarith only [h₁,mul_le_mul_of_nonneg_right hs hp,
      show 0≤log n*main k n z*harmonic T by positivity]
  have h₃ : (z:ℝ)*harmonic T ≤ T.card := by
    rw [harmonic,mul_sum]
    have h₄ (a : ℕ) (ha : a∈T) : (z:ℝ)*(1/(a:ℝ))≤1 := by
      have ha' := (mem_filter.mp ha).1
      have h₅ := root_lower ha'
      have h₆ : z<a := lt_of_not_ge fun hle => h₅.not_gt ((cut a).mp hle)
      rw [←mul_div_assoc,mul_one,div_le_one (by exact_mod_cast (hz.trans h₆))]
      exact_mod_cast h₆.le
    simpa using sum_le_sum h₄
  change _ ∧ (z:ℝ) < 2401*log n*T.card
  exact ⟨h₂,by linarith only [mul_lt_mul_of_pos_left h₂ (show (0:ℝ)<z by positivity),
    mul_le_mul_of_nonneg_left h₃ hl.le]⟩

#print axioms split_mass
#print axioms spread
end
end GN53.Sweep
