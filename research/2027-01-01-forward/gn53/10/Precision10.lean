import Dynamic10
namespace Barycenter.BV.Dynamic
open Finset Real Filter
noncomputable section
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 1024

def Precise (X : Data) (z : ℕ) := ∀ d r, 0<d → Nat.Coprime r d →
  (∀ i∈z.primesLE, Nat.Coprime d i) → d≤z^18 →
  |dif X z.primesLE d r|-remain X z.primesLE d ≤
    base X z.primesLE d * (if d=1 then 1/2000 else 1/50)

lemma log50 : log 50 ≤ 79/20 := by
  have h := Real.log_le_log (by norm_num : (0:ℝ)<50^100)
    (by norm_num : (50:ℝ)^100 ≤ 2^565)
  rw [Real.log_pow,Real.log_pow] at h
  push_cast at h
  linarith [Real.log_two_lt_d9]

lemma log18 : log 18 ≤ 2895/1000 := by
  have h := Real.log_le_log (by norm_num : (0:ℝ)<18^100)
    (by norm_num : (18:ℝ)^100 ≤ 2^417)
  rw [Real.log_pow,Real.log_pow] at h
  push_cast at h
  linarith [Real.log_two_lt_d9]

theorem precise_eventual :
    ∀ᶠ z : ℕ in atTop, ∀ X : Data, Ready X → sharp X z.primesLE → z^26 ≤ X.D →
    Precise X z := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨w,hw,hf,hl⟩ := ((eventually_ge_atTop (10000:ℕ)).and
    (eventually_from.and (hg.eventually_ge_atTop 1000))).exists
  filter_upwards [eventually_ge_atTop w,hg.eventually_ge_atTop (20*log ((w^w:ℕ):ℝ)+200)]
    with z hz hL X h ok hD d r hd hr co hmax
  change 20*log ((w^w:ℕ):ℝ)+200 ≤ log z at hL
  have hpw : 0 ≤ log ((w^w:ℕ):ℝ) := log_nonneg
    (by exact_mod_cast (show 1≤w^w from Nat.one_le_pow _ _ (by omega)))
  have hz0 : 0 < z := by omega
  have hD' : 0 < X.D := lt_of_lt_of_le (by positivity) hD
  have hlog : 0 ≤ log z := log_nonneg (by exact_mod_cast hz0)
  have hupper : scale z.primesLE z ≤ log z+1 :=
    scale_cap hz0 (fun a ha => hf a ((by exact_mod_cast hz : (w:ℝ)≤z).trans ha))
      (fun i hi => (ok.1 i hi).1) (fun i hi => (Nat.mem_primesLE.mp hi).1)
  have hbot := Real.log_le_log (by positivity : (0:ℝ)<(z:ℝ)^26)
    (by exact_mod_cast hD : (z:ℝ)^26 ≤ X.D)
  rw [Real.log_pow,Nat.cast_ofNat] at hbot
  have h₀ := dynamic h hD' hw hf hl z.primesLE z d r
  have hi : ∀ i∈z.primesLE, i≤z := fun i hi => (Nat.mem_primesLE.mp hi).1
  have hb := positive X h ok.1 d
  split
  · rename_i hd'
    have hcap : log d + log ((w^w:ℕ):ℝ) + 12*scale z.primesLE z ≤ log X.D := by
      rw [hd',Nat.cast_one,Real.log_one]
      linarith
    refine (h₀ 12 hz ok hi hd hr co (by norm_num) hcap).trans (mul_le_mul_of_nonneg_left ?_ hb)
    have hlog' := Real.log_le_log (by norm_num : (0:ℝ)<2000)
      (by norm_num : (2000:ℝ)≤2^11)
    rw [Real.log_pow,Nat.cast_ofNat] at hlog'
    rw [err,← Real.log_le_log_iff (by positivity) (by norm_num),Real.log_exp,
      Real.log_div (by norm_num) (by norm_num),Real.log_one]
    linarith [Real.log_two_lt_d9]
  have hmax' := Real.log_le_log (by positivity : (0:ℝ)<d)
    (by exact_mod_cast hmax : (d:ℝ) ≤ (z:ℝ)^18)
  rw [Real.log_pow,Nat.cast_ofNat] at hmax'
  have hcap : log d + log ((w^w:ℕ):ℝ) + 159/20*scale z.primesLE z ≤ log X.D := by
    linarith
  refine (h₀ (159/20) hz ok hi hd hr co (by norm_num) hcap).trans (mul_le_mul_of_nonneg_left ?_ hb)
  rw [err,← Real.log_le_log_iff (by positivity) (by norm_num),Real.log_exp,
    Real.log_div (by norm_num) (by norm_num),Real.log_one]
  linarith [log50]
#print axioms precise_eventual
end
end Barycenter.BV.Dynamic
