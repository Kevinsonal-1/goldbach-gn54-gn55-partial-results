import RootBound
import ProductLimit
/- This final finite specialization uses core_units and large_units from
   the slots line (ProductLimit via Base9). RootBound itself has no ANT import. -/
namespace GN53.Slots.Energy
open Finset Real
open scoped Classical
set_option maxHeartbeats 2200000
variable {P Q U : Finset ℕ} {Y R a k n b D : ℕ}

theorem loss_floor (hk : 4≤k) (hc : 2*(Y.primesLE \ P).card ≤ k^2) :
    1/(72*log k) ≤ loss Y P := by
  let V := Y.primesLE \ P
  have hz : 16 ≤ k^2 := (Nat.pow_le_pow_left hk 2)
  have h1 := core_units (A:=V.filter (fun i => i≤k^2)) hz
    (fun _ h => Nat.prime_of_mem_primesLE (mem_sdiff.mp (mem_filter.mp h).1).1)
    (fun _ h => (mem_filter.mp h).2)
  have h2 := large_units (A:=V.filter (fun i => ¬ i≤k^2)) hz
    ((Nat.mul_le_mul_left 2 (card_filter_le _ _)).trans hc)
    (fun _ h => lt_of_not_ge (mem_filter.mp h).2)
  have hlog : 0 < log k := log_pos (by exact_mod_cast (show 1<k by omega))
  rw [Nat.cast_pow,Real.log_pow] at h1
  norm_num at h1
  have h := mul_le_mul h1 h2 (by norm_num) (le_trans (by positivity) h1)
  unfold unitsProd at h
  rw [prod_filter_mul_prod_filter_not] at h
  unfold loss
  simp only [one_div] at h ⊢
  refine le_trans (le_of_eq ?_) h
  field_simp; ring

theorem fixed_dimensional (hq : ∀ y∈Q, eligible n y)
    (hp : P ⊆ Y.primesLE) (ha : ∀ p∈P, (roots n b U p).card = a)
    (hs : ∀ p∈P, 2*a ≤ p ∧ p<b ∧ p^8<n)
    (hy : 1 ≤ Y) (hr : 1 < R) (hcut : 8*(a:ℝ)*log Y ≤ log R)
    (hk : 4≤k) (hc : 2*(Y.primesLE \ P).card ≤ k^2) :
    ((starts Q U b D).card:ℝ) ≤
      (4/3)*D * (72*log k / log ((Y:ℝ)+1))^a + (R:ℝ)^4 := by
  have hlog : 0 < log k := log_pos (by exact_mod_cast (show 1<k by omega))
  have hx : 0 < log ((Y:ℝ)+1) := log_pos (by
    have : 0 < (Y:ℝ) := by exact_mod_cast hy
    linarith)
  have hm := mul_le_mul_of_nonneg_left (loss_floor hk hc) hx.le
  rw [←mul_div_assoc,mul_one] at hm
  refine (shifted_upper hq hp ha hs hy hr hcut).trans (add_le_add ?_ le_rfl)
  rw [show 72*log k / log ((Y:ℝ)+1) = (log ((Y:ℝ)+1) / (72*log k))⁻¹ by rw [inv_div], inv_pow,←div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ (by positivity) hm a)
#print axioms loss_floor
#print axioms fixed_dimensional
end GN53.Slots.Energy

