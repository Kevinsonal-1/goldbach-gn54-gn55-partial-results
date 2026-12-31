import Sharp11
-- The Cauchy-Schwarz estimate is from ninth/Base9.lean. Compare tenth/Rich10.lean.
namespace Barycenter.BV.Dynamic.Front
open Filter Finset Real
open AnalyticNumberTheory.PrimeDistribution
noncomputable section
set_option maxHeartbeats 1600000

lemma width (B : ℝ) :
    ∀ᶠ x : ℕ in atTop, ∀ H : ℕ, 0<H → log H ≤ 49999/100000*log x →
      (H:ℝ) ≤ (x:ℝ)^(1/2:ℝ)/(log x)^B := by
  have hc := tendsto_natCast_atTop_atTop (R:=ℝ)
  have h := (isLittleO_log_rpow_rpow_atTop B (by norm_num : (0:ℝ)<1/100000)).tendsto_div_nhds_zero
  filter_upwards [hc.eventually (h.eventually (gt_mem_nhds zero_lt_one)),
    eventually_ge_atTop (2:ℕ)] with x hh hx H hH hD
  have hx' : (1:ℝ)<x := by exact_mod_cast hx
  have hl : 0 < log x := log_pos hx'
  change (log x)^B / (x:ℝ)^(1/100000:ℝ) < 1 at hh
  rw [div_lt_one (by positivity)] at hh
  have hv : (H:ℝ) ≤ (x:ℝ)^(49999/100000:ℝ) := by
    rw [←Real.log_le_log_iff (by positivity) (by positivity),
      Real.log_rpow (by positivity)]
    exact hD
  rw [le_div_iff₀ (by positivity)]
  refine (mul_le_mul hv hh.le (by positivity) (by positivity)).trans_eq ?_
  rw [← Real.rpow_add (by positivity)]
  norm_num

theorem error :
    ∀ᶠ x : ℕ in atTop, ∀ H : ℕ, 0<H → log H ≤ 49999/100000*log x →
      errsum x H x * (log x)^6 ≤ x := by
  obtain ⟨B,C,hC,h⟩ := bombieriVinogradov_theta (47:ℝ)
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [width B,hg.eventually_ge_atTop 1,hg.eventually_ge_atTop (4*C*exp 544),
    eventually_ge_atTop (16:ℕ)] with x h₀ hl he hx H hd hD
  change 1 ≤ log x at hl
  change 4*C*exp 544 ≤ log x at he
  have hp : 0 < log x := by linarith
  have hb := h (by exact_mod_cast (show 2 ≤ x by omega))
    (by exact_mod_cast (show 1 ≤ H by omega)) (h₀ H hd hD)
  rw [Nat.floor_natCast,show (47:ℝ)=((47:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hb
  have hd' : H ≤ x := by
    have ht : (H:ℝ) ≤ x := (Real.log_le_log_iff (by positivity) (by positivity)).mp (by linarith)
    exact_mod_cast ht
  have hc := (cs hx hl (le_refl x) hd').trans (mul_le_mul_of_nonneg_right hb (by positivity))
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (by positivity)
  rw [mul_pow]
  refine le_trans (mul_le_mul_of_nonneg_right hc (sq_nonneg _)) ?_
  have h₁ := he.trans (show log x ≤ (log x)^2 by nlinarith)
  field_simp
  linarith [mul_le_mul_of_nonneg_left h₁ (sq_nonneg (x:ℝ))]

theorem relative :
    ∀ᶠ x : ℕ in atTop, ∀ H : ℕ, 0<H → log H ≤ 49999/100000*log x →
      10^8*(cap*(log x)^4) * errsum x H x ≤ x := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [error,hg.eventually_ge_atTop (10^8*cap),hg.eventually_ge_atTop 1]
    with x he hh hx H hp hD
  change 10^8*cap ≤ log x at hh
  change 1 ≤ log x at hx
  have h : 0 ≤ errsum x H x := sum_nonneg (fun T _ => mul_nonneg (by positivity) (cut_pos _ _ _))
  have h₁ : 10^8*cap ≤ (log x)^2 := hh.trans (by nlinarith)
  refine le_trans ?_ (he H hp hD)
  linarith only [mul_le_mul_of_nonneg_right h₁ (mul_nonneg (by positivity : 0≤(log x)^4) h)]

#print axioms relative
end
end Barycenter.BV.Dynamic.Front

namespace Barycenter.BV.Dynamic.Front
open Filter Finset Real
noncomputable section
set_option maxHeartbeats 1700000

lemma sub_primes {i j : ℕ} (h : i≤j) : i.primesLE ⊆ j.primesLE := by
  intro p hp
  obtain ⟨hi,hp⟩ := Nat.mem_primesLE.mp hp
  exact Nat.mem_primesLE.mpr ⟨hi.trans h,hp⟩

lemma trim {x H y z : ℕ} (hz : 16 ≤ z) (h₁ : z ≤ x) (h₂ : y ≤ x)
    (h : 10^8*(cap*(log x)^4)*errsum x H x ≤ x) :
    10^8*(cap*(log z)^4)*errsum x H y ≤ x := by
  have hc : 0<cap := by linarith [cap_pos]
  have hl : 0 ≤ log z := log_nonneg (by exact_mod_cast (show 1 ≤ z by omega))
  have h₀z : 0 < z := by omega
  have hxy := log_le_log (by positivity) (by exact_mod_cast h₁ : (z:ℝ) ≤ x)
  have hs : errsum x H y ≤ errsum x H x :=
    sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr (sub_primes h₂))
      (fun _ _ _ => mul_nonneg (by positivity) (cut_pos _ _ _))
  have h₀ : 0 ≤ errsum x H y := sum_nonneg (fun _ _ => mul_nonneg (by positivity) (cut_pos _ _ _))
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hl hxy 4) hc.le) (by norm_num)) hs h₀ (by positivity)).trans h

theorem pair_error :
    ∀ᶠ u : ℕ in atTop, ∀ v H z : ℕ, u < v → v ≤ 32*(v-u) → 0<H →
      log H ≤ 49999/100000*log u → 16 ≤ z → z ≤ u →
      ∀ R, Mild (system u v H R) z.primesLE →
        10000*remain (system u v H R) u.primesLE 1 ≤ mass0 (system u v H R) z := by
  obtain ⟨a,ha⟩ := eventually_atTop.mp relative
  filter_upwards [eventually_ge_atTop a] with u h₀ v H z hv len hh hw hz hzu R hR
  have h₀u : 0 < u := by omega
  have hlog := log_le_log (by positivity) (by exact_mod_cast hv.le : (u:ℝ) ≤ v)
  have h₁ := trim hz hzu le_rfl (ha u h₀ H hh hw)
  have h₂ := trim hz (hzu.trans hv.le) hv.le
    (ha v (h₀.trans hv.le) H hh (by linarith))
  let X := system u v H R
  let C := cap*(log z)^4
  have ht : 10^8*C*remain X u.primesLE 1 ≤ (v:ℝ)+u := by
    unfold X C
    rw [rem_eq,mul_add]
    exact add_le_add h₂ h₁
  have hm : (v:ℝ)-u ≤ C * mass0 X z := floor_mass (input hv.le H R) hz hR
  have hv' : (u:ℝ) ≤ v := by exact_mod_cast hv.le
  have he : (v:ℝ)+32*u ≤ 32*v := by exact_mod_cast (show v+32*u ≤ 32*v by omega)
  have hc : 0<C := by
    have hc₀ : 0<cap := by linarith [cap_pos]
    have : 0 < log z := log_pos (by exact_mod_cast (show 1<z by omega))
    unfold C
    positivity
  apply le_of_mul_le_mul_left _ hc
  change C * (10000*remain X u.primesLE 1) ≤ C * mass0 X z
  linarith only [h₁,h₂,ht,hm,hv',he]

#print axioms pair_error
end
end Barycenter.BV.Dynamic.Front
