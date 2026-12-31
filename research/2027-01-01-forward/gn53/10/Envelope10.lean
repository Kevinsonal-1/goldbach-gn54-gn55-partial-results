import Upper10
namespace Barycenter.BV.Dynamic
open Finset Real Filter
noncomputable section
set_option maxHeartbeats 2200000

def cost (x : ℝ) := 51/8 + max (4-x) 0

lemma cost_lo (x : ℝ) : 51/8 ≤ cost x := le_add_of_nonneg_right (le_max_right _ _)
lemma cost_hi (x : ℝ) : 10-x+3/8 ≤ cost x := by
  unfold cost
  linarith [le_max_left (4-x) (0:ℝ)]

lemma short_envelope {x : ℝ} (hx : x ≤ 10) (hs : 1099/100-x ≤ 4) :
    (10-x)*shallowFactor (1099/100-x) ≤ cost x := by
  refine le_trans ?_ (cost_lo x)
  have h : 0 < 1099/100-x := by linarith
  rw [shallowFactor,← mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hx)]

lemma tangent {u a c : ℝ} (hc : c ≤ exp a) (hu : 0 ≤ 1+(u-a)) :
    c * (1+(u-a)) ≤ exp u := by
  refine le_trans (mul_le_mul hc (by linarith [Real.add_one_le_exp (u-a)] :
    1+(u-a) ≤ exp (u-a)) hu (exp_pos a).le) ?_
  rw [← Real.exp_add,show a+(u-a)=u by ring]

lemma long_envelope {x : ℝ} (hs : 4 ≤ 1099/100-x) :
    (10-x)*(1+err (1099/100-x)) ≤ cost x := by
  let y := 1099/100-x-4
  have hy : 0 ≤ y := by unfold y; linarith
  have hx : 10-x = 301/100+y := by unfold y; ring
  have h₀ : err (1099/100-x) = (exp y)⁻¹ := by
    rw [err,← exp_neg]
    unfold y;ring_nf
  rw [mul_add,mul_one,h₀,← div_eq_mul_inv,← le_sub_iff_add_le',div_le_iff₀ (exp_pos _)]
  have h₁ : 1473/200-(1099/100-x) ≤ cost x-(10-x) := by linarith [cost_lo x]
  have h₂ : 673/200-y ≤ cost x-(10-x) := by unfold y; exact by linarith
  have h₃ : 3/8 ≤ cost x-(10-x) := by linarith [cost_hi x]
  have h₄ : 4 ≤ exp (3/2) := by
    have h := tangent (u:=3/2) (a:=1) (by linarith [Real.exp_one_gt_d9] : 27/10 ≤ exp 1) (by norm_num)
    linarith
  have h₅ : 23/2 ≤ exp (5/2) := by
    have hhalf : 8/5 ≤ exp (1/2) := by
      have h := exp_add (1/2) (1/2)
      rw [show (1:ℝ)/2+1/2=1 by norm_num] at h
      nlinarith [Real.exp_one_gt_d9,Real.exp_pos (1/2)]
    rw [show (5:ℝ)/2=1+1+1/2 by norm_num,exp_add,exp_add]
    have ha : 27/10 ≤ exp 1 := by linarith [Real.exp_one_gt_d9]
    linarith [mul_le_mul (mul_le_mul ha ha (by norm_num) (exp_pos _).le) hhalf
      (by norm_num) (by positivity)]
  by_cases h : y≤3/2
  · refine le_trans ?_ (mul_le_mul h₂ (Real.add_one_le_exp y) (by linarith) (by linarith))
    nlinarith only [hx,mul_nonneg hy (sub_nonneg.mpr h),hy,h]
  have hm := tangent (u:=y) h₄ (by linarith)
  by_cases h' : y ≤ 5/2
  · refine le_trans ?_ (mul_le_mul h₂ hm (by linarith) (by linarith))
    nlinarith only [hx,mul_nonneg (sub_nonneg.mpr (not_le.mp h).le) (sub_nonneg.mpr h'),h,h']
  have hn := tangent (u:=y) h₅ (by linarith)
  by_cases h'' : y ≤ 3
  · refine le_trans ?_ (mul_le_mul h₂ hn (by linarith) (by linarith))
    nlinarith only [hx,mul_nonneg (sub_nonneg.mpr (not_le.mp h').le) (sub_nonneg.mpr h''),h',h'']
  refine le_trans ?_ (mul_le_mul h₃ hn (by linarith) (by linarith))
  linarith

def ratio (z l : ℕ) := log l / log z
def penalty (z l : ℕ) := 10-ratio z l
def Price (X : Data) (z : ℕ) : Prop :=
  ∀ d r, 0<d → Nat.Coprime r d → (∀ i∈z.primesLE, Nat.Coprime d i) → d≤z^10 →
    penalty z d * (actual X z.primesLE d r-remain X z.primesLE d) ≤
      base X z.primesLE d * cost (ratio z d)

lemma ratio_bounds {z d : ℕ} (hz : 1 < z) (hd : 0 < d) (hu : d≤z^10) :
    0 ≤ ratio z d ∧ ratio z d ≤ 10 := by
  have hl : 0 < log z := log_pos (by exact_mod_cast hz)
  have hd' : 0 ≤ log d := log_nonneg (by exact_mod_cast hd)
  have hu' := log_le_log (by positivity : (0:ℝ)<d) (by exact_mod_cast hu : (d:ℝ) ≤ (z:ℝ)^10)
  rw [Real.log_pow,Nat.cast_ofNat] at hu'
  rw [ratio,div_le_iff₀ hl]
  exact ⟨by positivity,hu'⟩

theorem price_eventual :
    ∀ᶠ z : ℕ in atTop, ∀ X : Data, Ready X → sharp X z.primesLE → z^11 ≤ X.D →
    Price X z ∧ (999/1000*base X z.primesLE 1 ≤ actual X z.primesLE 1 0 + remain X z.primesLE 1) := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨w,hw,hf,hl⟩ := ((eventually_ge_atTop (10000:ℕ)).and
    (eventually_from.and (hg.eventually_ge_atTop 1000))).exists
  filter_upwards [eventually_ge_atTop w,hg.eventually_ge_atTop (100*log ((w^w:ℕ):ℝ)+1200)]
    with z hz hL X h ok hD
  change 100*log ((w^w:ℕ):ℝ)+1200 ≤ log z at hL
  have hz0 : 0 < z := by omega
  have hD' : 0 < X.D := lt_of_lt_of_le (by positivity) hD
  have hlog : 0 < log z := log_pos (by exact_mod_cast (show 1 < z by omega))
  have hi : ∀ i∈z.primesLE, i≤z := fun i hi => (Nat.mem_primesLE.mp hi).1
  have hupper : scale z.primesLE z ≤ log z+1 :=
    scale_cap hz0 (fun a ha => hf a ((by exact_mod_cast hz : (w:ℝ)≤z).trans ha))
      (fun i hi => (ok.1 i hi).1) hi
  have hbot := Real.log_le_log (by positivity : (0:ℝ)<(z:ℝ)^11)
    (by exact_mod_cast hD : (z:ℝ)^11 ≤ X.D)
  rw [Real.log_pow,Nat.cast_ofNat] at hbot
  have hcap (d : ℕ) (hd : 0<d) (hu : d≤z^10) :
      log d + log ((w^w:ℕ):ℝ) + (1099/100-ratio z d)*scale z.primesLE z ≤ log X.D := by
    obtain ⟨hn,hx⟩ := ratio_bounds (by omega) hd hu
    have he : ratio z d*log z = log d := div_mul_cancel₀ _ hlog.ne'
    linarith only [he,hbot,hn,hL,mul_le_mul_of_nonneg_left hupper (by linarith : 0≤1099/100-ratio z d)]
  constructor
  · intro d r hd hr co hu
    have hx := (ratio_bounds (by omega) hd hu).2
    have hp : 0 ≤ penalty z d := sub_nonneg.mpr hx
    have hb := positive X h ok.1 d
    by_cases hs : 1099/100-ratio z d ≤ 4
    · have hh := short_upper h hD' hw hf hl _ z d r _ hz ok hi hd hr co
        (by linarith : 0<1099/100-ratio z d) (by linarith) (hcap _ hd hu)
      refine (mul_le_mul_of_nonneg_left hh hp).trans ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (short_envelope hx hs) hb
    have hh := dynamic h hD' hw hf hl _ z d r _ hz ok hi hd hr co
      (by linarith : 3≤1099/100-ratio z d) (hcap _ hd hu)
    have hh' := le_abs_self (dif X z.primesLE d r)
    unfold dif at hh hh'
    have he : actual X z.primesLE d r-remain X z.primesLE d ≤
        base X z.primesLE d * (1+err (1099/100-ratio z d)) := by linarith
    refine (mul_le_mul_of_nonneg_left he hp).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (long_envelope (not_le.mp hs).le) hb
  have hc := hcap 1 (by decide) (Nat.one_le_pow _ _ hz0)
  rw [ratio,Nat.cast_one,Real.log_one,zero_div,sub_zero] at hc
  have hh := dynamic h hD' hw hf hl _ z 1 0 _ hz ok hi (by decide) (by decide)
    (fun _ _ => Nat.coprime_one_left _) (by norm_num : (3:ℝ)≤1099/100) (by rw [Nat.cast_one,Real.log_one];exact hc)
  have he : err (1099/100) ≤ 1/1000 := by
    have hlog' := Real.log_le_log (by norm_num : (0:ℝ)<1000) (by norm_num : (1000:ℝ)≤2^10)
    rw [Real.log_pow,Nat.cast_ofNat] at hlog'
    rw [err,← Real.log_le_log_iff (by positivity) (by norm_num),Real.log_exp,
      Real.log_div (by norm_num) (by norm_num),Real.log_one]
    linarith [Real.log_two_lt_d9]
  have hneg := neg_le_abs (dif X z.primesLE 1 0)
  unfold dif at hh hneg
  linarith only [hh,hneg,mul_le_mul_of_nonneg_left he (positive X h ok.1 1)]
#print axioms price_eventual
end
end Barycenter.BV.Dynamic
