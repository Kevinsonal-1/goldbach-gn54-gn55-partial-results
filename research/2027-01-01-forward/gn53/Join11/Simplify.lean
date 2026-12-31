import Link
open AnalyticNumberTheory.PrimeDistribution Finset Real
open scoped Classical
noncomputable section
namespace GN53.ChenMean
set_option maxHeartbeats 1900000

lemma tot_pos (X : ℕ) : 0 ≤ tot X := sum_nonneg fun _ _ => by positivity

lemma volume_le (X U : ℕ) : volume X U ≤ (X:ℝ)*tot X := by
  unfold volume tot
  rw [mul_sum]
  have sub : Ioc U (X/U) ⊆ Icc 1 X := fun i hi =>
    mem_Icc.mpr ⟨Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hi).1),
      (mem_Ioc.mp hi).2.trans (Nat.div_le_self _ _)⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity))
  apply sum_le_sum
  intro i hi
  have hh := (mem_Icc.mp (sub hi)).1
  have hp := Nat.totient_pos.mpr hh
  rw [←div_eq_mul_inv,le_div_iff₀ (by positivity)]
  exact_mod_cast (Nat.mul_le_mul_left (X/i) (Nat.totient_le i)).trans (Nat.div_mul_le_self _ _)

lemma norm_le {X U : ℕ} (hu : 1 ≤ U) {a : ℕ → ℂ} (ha : ∀ i, ‖a i‖ ≤ 1) :
    massNorm a X U ≤ 7*volume X U := by
  unfold massNorm volume
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  have hi' := mem_Ioc.mp hi
  have h : U ≤ X/i := (Nat.le_div_iff_mul_le (by omega : 0 < i)).mpr (by
    rw [mul_comm]; exact (Nat.le_div_iff_mul_le hu).mp hi'.2)
  have hh := Chebyshev.psi_mono (Nat.cast_le.mpr h : (U:ℝ) ≤ (X/i:ℕ))
  unfold line
  rw [norm_mul,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hh)]
  refine (mul_le_of_le_one_left (sub_nonneg.mpr hh) (ha _)).trans ?_
  refine (sub_le_self _ (Chebyshev.psi_nonneg _)).trans ?_
  exact (Chebyshev.psi_le_const_mul_self (by positivity)).trans
    (mul_le_mul_of_nonneg_right (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)])
      (by positivity))

lemma charge_le {X Q : ℕ} (hq : 1 ≤ Q) (hx : Q ≤ X) :
    charge Q X ≤ 4*(log X)^2 := by
  have hl : 0 ≤ log X := log_nonneg (by exact_mod_cast hq.trans hx)
  have hq' : (1:ℝ) ≤ Q := by exact_mod_cast hq
  have he := log_le_log (by linarith : 0 < (Q:ℝ)) (Nat.cast_le.mpr hx)
  unfold charge
  rw [Nat.cast_mul,log_mul (by positivity) (by positivity),sq,←mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hl
  rw [div_le_iff₀ (log_pos one_lt_two)]
  nlinarith only [he,hl,mul_le_mul_of_nonneg_right (Real.log_two_gt_d9.le) hl]

/-- Abstract all polylogarithmic terms into a common positive upper bound G. -/
theorem simplify {C G : ℝ} {A X U Q z : ℕ} {a : ℕ → ℂ}
    (hC : 0 < C) (ha : ∀ i, ‖a i‖ ≤ 1)
    (hu : 1 ≤ U) (hl : 1 ≤ log U) (hx : U ≤ X)
    (hq : 1 ≤ Q) (hqx : Q ≤ X) (hg : 1 + log X ≤ G) (ht : tot X ≤ G)
    (hz : (log U)^A ≤ z) (hU : ((log U)^A)^2 ≤ U)
    (hQ : (log U)^A * Q ≤ √X) :
    (log U)^A * budget C (2*A) A X U Q z a ≤ (12350+2*C)*G^8*X := by
  let R := (log U)^A
  have h₀ : 0 < log U := by linarith
  have hr : 1 ≤ R := one_le_pow₀ hl
  have hp : 0 < R := by linarith
  have hp' : (0:ℝ)<z := hp.trans_le hz
  have hX : (1:ℝ) ≤ X := by exact_mod_cast hu.trans hx
  have hXu : (0:ℝ) < X := by linarith
  have hL := log_nonneg hX
  have hg₀ : 1 ≤ G := by linarith
  have hg' : 0 < G := by linarith
  have hQ₁ : (1:ℝ) ≤ Q := by exact_mod_cast hq
  have hQ₂ := log_nonneg hQ₁
  have hQ₃ := log_le_log (by linarith : 0 < (Q:ℝ)) (Nat.cast_le.mpr hqx)
  have hlQ : 1+log Q ≤ G := by linarith
  have hh : R ≤ √U := (Real.le_sqrt hp.le (by positivity)).mpr hU
  have hh' : 0 < √U := hp.trans_le hh
  have hqX : R*(Q*√X) ≤ X := by
    rw [← mul_assoc]
    simpa [←sq,Real.sq_sqrt (by positivity : (0:ℝ) ≤ X)] using
      mul_le_mul_of_nonneg_right hQ (sqrt_nonneg X)
  have huX : R*(X/√U) ≤ X := by
    rw [←mul_div_assoc,div_le_iff₀ hh']
    nlinarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) X)]
  have hm : R*major R X U Q ≤ 12288*G^7*X := by
    have hh₁ : R*((X:ℝ)/R+Q*√X+X/√U) ≤ 3*X := by
      rw [mul_add,mul_add,mul_div_cancel₀ _ hp.ne']
      linarith only [hqX,huX]
    have hh₂ : 4096*(1+log Q)*(1+log X)^6 ≤ 4096*G*G^6 := by gcongr
    unfold major
    linarith only [mul_le_mul hh₂ hh₁ (by positivity) (by positivity)]
  have hv : volume X U ≤ X*G :=
    (volume_le X U).trans (mul_le_mul_of_nonneg_left ht (by positivity))
  have hch : charge Q X ≤ 4*G^2 :=
    (charge_le hq hqx).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hL (by linarith : log X ≤ G) _) (by norm_num))
  have hsize : (R^2)*((X/U:ℕ):ℝ) ≤ X := by
    apply le_trans (mul_le_mul_of_nonneg_right hU (Nat.cast_nonneg _))
    exact_mod_cast Nat.mul_div_le X U
  have hcost : R^2*(2*charge Q X*((X/U:ℕ):ℝ)) ≤ 8*G^2*X := by
    linarith only [mul_le_mul hch hsize (by positivity) (by positivity)]
  have hmin : R*(R*minor C (2*A) X U Q) ≤ 2*C*G*X+8*G^2*X := by
    unfold minor
    rw [mul_comm 2 A,pow_mul]
    change R*(R*(2*(C/R^2)*volume X U + _)) ≤ _
    have hcan : R^2*(2*(C/R^2)*volume X U) = 2*C*volume X U := by field_simp
    linarith only [hcan,hcost,mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 2*C)]
  have htot : tot Q ≤ G :=
    (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hqx) (fun _ _ _ => by positivity)).trans ht
  have ht₀ := tot_pos Q
  have hex : R*cost C (2*A) A X U Q ≤ G*(12288*G^7*X+2*C*G*X+8*G^2*X) := by
    change R*(tot Q * (major R X U Q + R*minor C (2*A) X U Q)) ≤ _
    rw [mul_left_comm,mul_add,add_assoc (12288*G^7*X)]
    exact (mul_le_mul_of_nonneg_left (add_le_add hm hmin) ht₀).trans
      (mul_le_mul_of_nonneg_right htot (by positivity))
  have hv₁ : R*(2*charge Q X*((X/U:ℕ):ℝ)) ≤ 8*G^2*X := by
    have hcc : 0 ≤ charge Q X := mul_nonneg (div_nonneg
      (log_nonneg (by exact_mod_cast Nat.mul_pos hq hq)) (log_pos one_lt_two).le) hL
    exact le_trans (mul_le_mul_of_nonneg_right (by nlinarith : R ≤ R^2) (by positivity)) hcost
  have hv₂ : R*(z:ℝ)⁻¹ ≤ 1 := by rwa [← div_eq_mul_inv,div_le_one hp']
  have hmass := (norm_le (X:=X) hu ha).trans (mul_le_mul_of_nonneg_left hv (by norm_num))
  have hloss : R*loss a Q X U z ≤ 8*G^3*X + 14*G^2*X := by
    have h₁ := mul_le_mul_of_nonneg_right hv₁ ht₀
    have h₂ := mul_le_mul_of_nonneg_right htot (by positivity : 0 ≤ 8*G^2*X)
    have h₃ := mul_le_mul hv₂ hmass (show 0 ≤ massNorm a X U from sum_nonneg fun _ _ => norm_nonneg _)
      (by norm_num)
    have h₄ := mul_le_mul_of_nonneg_left h₃ ht₀
    have h₅ := mul_le_mul_of_nonneg_right htot (by positivity : 0 ≤ 7*(X*G))
    unfold loss
    linarith only [h₁,h₂,h₄,h₅]
  have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hg₀ (by decide : 2 ≤ 8))
    (Nat.cast_nonneg (α:=ℝ) X)
  have h₃ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hg₀ (by decide : 3 ≤ 8))
    (Nat.cast_nonneg (α:=ℝ) X)
  change R*(cost C (2*A) A X U Q + loss a Q X U z) ≤ _
  linarith only [hex,hloss,h₂,h₃,mul_le_mul_of_nonneg_left h₂ hC.le,
    show 0 ≤ G^8*X by positivity]

#print axioms volume_le
#print axioms norm_le
#print axioms charge_le
#print axioms simplify
end GN53.ChenMean
