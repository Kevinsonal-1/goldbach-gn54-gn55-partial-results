import DivisorFloor
import Narrow8
/- Adapted from Base8.anchoredModel_floor and Narrow8.eventually_major.
   Same analytic errors, with the retained factor u/φ(u) only on the main term.
   Upstream sources and Apache-2.0 credits as in Base8 and Narrow8. -/
namespace GN53.Slots
open Finset Filter MeasureTheory
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open GoldbachMajorArc BulkCircle
noncomputable section
set_option maxHeartbeats 1800000
theorem divisor_model (M Q n m u : ℕ) (hu : 0<u) (hd : u ∣ n) (huQ : u≤Q) (hM : 0 < M) (hQ : 1 ≤ Q)
    (hdis : 2*Q ≤ M) (hmode : m ≤ M) (heven : Even n) :
    density u * ((M : ℝ) / 72) - 4 * Real.sqrt Q * ((M : ℝ) - m) ≤ anchoredModel M Q n m := by
  let W (q : ℕ) := if q ≤ Q then kernelMass M (blockWidth M Q q) else 0
  have hMr : 0 < (M : ℝ) := by exact_mod_cast hM
  have hQr : 1 ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hwr (q : ℕ) : 0 ≤ blockWidth M Q q := by unfold blockWidth; positivity
  have hn' : 0 ≤ (M : ℝ) - m := sub_nonneg.mpr (by exact_mod_cast hmode)
  have hnon (q : ℕ) : 0 ≤ W q := by
    dsimp only [W]; split_ifs
    · apply intervalIntegral.integral_nonneg (by linarith [hwr q]); intro t _; exact sq_nonneg _
    · rfl
  have hmono (i j : ℕ) (hi : 0 < i) (hij : i ≤ j) : W j ≤ W i := by
    by_cases hj : j ≤ Q
    · simp only [W, ite_eq_left hj, ite_eq_left (hij.trans hj)]
      apply kernelMass_mono (hwr j)
      apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos (by exact_mod_cast hi) hMr)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hij) hMr.le
    · simp only [W, ite_eq_right hj]; exact hnon i
  have hsum := divisor_floor heven hu hd huQ W hnon hmono (by intro q hq; simp [W, not_le.mpr hq])
  have h1 : 1 / (6*(M : ℝ)) ≤ blockWidth M Q u := by
    unfold blockWidth
    have hu' : (u:ℝ) ≤ Q := by exact_mod_cast huQ
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hu' hMr.le, mul_le_mul_of_nonneg_right hQr hMr.le]
  have hmodel : density u * ((M : ℝ) / 72) ≤ ∑ q ∈ Icc 1 Q, (coefficient q n).re * W q := by
    rw [show W u = kernelMass M (blockWidth M Q u) by simp [W, huQ]] at hsum
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans (one_le_density hu))) hsum
    linarith [kernelMass_floor hM h1]
  have hdiff (q : ℕ) (hq : q ∈ Icc 1 Q) :
      (coefficient q n).re * W q - (coefficient q n).re *
        (∫ t in -(blockWidth M Q q)..blockWidth M Q q, (GoldbachEstermannKernel.twisted M m t).re) ≤
      ‖coefficient q n‖ * ((M : ℝ) - m) := by
    have hle : blockWidth M Q q ≤ 1/2 := by
      have hq' : (1 : ℝ) ≤ q := by exact_mod_cast (mem_Icc.mp hq).1
      have hdis' : 2 * (Q : ℝ) ≤ M := by exact_mod_cast hdis
      unfold blockWidth
      apply (div_le_iff₀ (mul_pos (by linarith) hMr)).mpr
      nlinarith [mul_le_mul_of_nonneg_right hq' hMr.le]
    obtain ⟨hpos,hloss⟩ := GoldbachEstermannKernel.loss_on_interval M m hmode
      (neg_le_neg hle) (by linarith [hwr q] : -(blockWidth M Q q) ≤ blockWidth M Q q) hle
    rw [← mul_sub, show W q = kernelMass M (blockWidth M Q q) by simp [W, (mem_Icc.mp hq).2]]
    exact mul_le_mul (Complex.re_le_norm _) hloss hpos (norm_nonneg _)
  have htot := Finset.sum_le_sum hdiff
  rw [sum_sub_distrib, ← sum_mul] at htot
  have hcoef := mul_le_mul_of_nonneg_right (sum_norm_coefficient_le_sqrt Q n) hn'
  unfold anchoredModel
  linarith

theorem divisor_major (B : ℕ) (hB : 0<B) :
    ∀ᶠ x : ℕ in atTop, ∀ L R D n m : ℕ, x≤64*D*Polylog.cutoff B x → 0<L → L+D+1≤x → 0<R → R+D+1≤x →
      n=m+(L+1)+(R+1) → Even n → m≤D →
      let Q := Polylog.cutoff B x
      2*Q^2<D → 4*Real.sqrt Q*((D:ℝ)-m) ≤ (D:ℝ)/1000 →
      ∀ u : ℕ, 0<u → u ∣ n → u ≤ Q → density u * ((D:ℝ)/90) ≤ (GoldbachBlockGeometry.majorContribution Q D (cross L R D n)).re := by
  obtain ⟨M,hM,hpre⟩ := Polylog.uniform_prefix_error B (B*7) hB
  let C : ℝ := 2048000*(4^B)^7
  have hlim := (Polylog.envelope_saving B (B*7) M).const_mul C
  simp only [mul_zero] at hlim
  filter_upwards [hpre,hlim.eventually_lt_const (by norm_num : (0:ℝ)<1/(64*1000)),eventually_ge_atTop (2:ℕ)] with x hpre herr hx2
  intro L R D n m hx hL hux hR hur hn he hm Q hsep hshort u hu hd huQ
  have hQr : 1≤Q := pow_pos (Nat.log_pos (by decide : 1<2) (by omega : 2≤x+2)) _
  have hD : 0<D := by omega
  let env := Polylog.errorEnvelope B (B*7) M x
  have hE : 0 ≤ env := by unfold env Polylog.errorEnvelope; positivity
  have hact := major_error hx hL hux hR hur hn hsep hQr hE hpre
  have hmodel := divisor_model D Q n m u hu hd huQ hD hQr
    (by nlinarith only [hsep,Nat.le_self_pow (by decide : 2 ≠ 0) Q]) hm he
  have hpow := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) Q) (Polylog.cutoff_le_log B hx2) 7
  have hcomp : (Q:ℝ)^7 ≤ (4^B)^7*(Real.log x)^(B*7) := by
    simpa only [mul_pow,pow_mul] using hpow
  have hxr : 0 < (x:ℝ) := by exact_mod_cast (show 0<x by omega)
  change C*(((Real.log x)^(B*7)*env)/(x:ℝ)) < _ at herr
  rw [←mul_div_assoc, div_lt_iff₀ hxr] at herr
  dsimp [C] at herr
  have hxd : (x:ℝ)≤64*D*Q := by exact_mod_cast hx
  have hsm : 2048000*(Q:ℝ)^6*env ≤ (D:ℝ)/1000 := by
    apply le_of_mul_le_mul_right _ (by exact_mod_cast hQr : (0:ℝ) < Q)
    linarith only [herr,hxd,mul_le_mul_of_nonneg_right hcomp hE]
  linarith only [hsm,hact,hmodel,hshort,mul_le_mul_of_nonneg_right (one_le_density hu) (Nat.cast_nonneg (α:=ℝ) D)]

#print axioms divisor_major
end
end GN53.Slots
