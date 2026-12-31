import Base8
/- Adaptation of the two-window circle method from the local accepted
Conjectures.Goldbach.EstermannAlmostAllPolylog, SHA-256
75f5a5116112cba5344220d099f497e66618df419ead6ba0b26f6369e2fe9a22.
See Base8 and the inline attribution comments for its upstream sources.
New: unequal starting positions, a positive threshold, target block
[N,2N) and a first-prime band strictly below N/2. -/
namespace Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
set_option maxHeartbeats 1500000
section
open Finset Filter MeasureTheory
namespace BulkCircle
open GoldbachMajorArc
noncomputable section
def cross (L R D n : ℕ) (t : ℝ) := S L D t * S R D t * phase (-(n:ℝ)*t)

theorem remove_phase (q a L R D n m : ℕ) (hn : n=m+(L+1)+(R+1)) (t : ℝ) :
    ‖cross L R D n (GoldbachBlockGeometry.center q a+t) -
      (unitMean q a ^2*phase (-(n:ℝ)*GoldbachBlockGeometry.center q a)) *
        GoldbachEstermannKernel.twisted D m t‖ =
      ‖S L D (GoldbachBlockGeometry.center q a+t)*S R D (GoldbachBlockGeometry.center q a+t) -
        (unitMean q a*U L D t)*(unitMean q a*U R D t)‖ := by
  let r := GoldbachBlockGeometry.center q a
  have hR : (n:ℝ) = (m:ℝ)+((L:ℝ)+1)+((R:ℝ)+1) := by exact_mod_cast hn
  have he : phase (((L:ℝ)+1)*t) * phase (((R:ℝ)+1)*t) * phase (-(n:ℝ)*(r+t)) =
      phase (-(n:ℝ)*r) * phase (-(m:ℝ)*t) := by
    rw [←phase_add,←phase_add,←phase_add]; congr 1; rw [hR]; ring
  have hmodel : (unitMean q a*U L D t)*(unitMean q a*U R D t) * phase (-(n:ℝ)*(r+t)) =
    (unitMean q a^2*phase (-(n:ℝ)*r))*GoldbachEstermannKernel.twisted D m t := by
    rw [shifted_kernel,shifted_kernel]
    change _ = (_*_)*((kernel D t)^2 * phase (-(m:ℝ)*t))
    calc
      _ = unitMean q a^2 * kernel D t^2 *
        (phase (((L:ℝ)+1)*t) * phase (((R:ℝ)+1)*t) * phase (-(n:ℝ)*(r+t))) := by ring
      _ = _ := by rw [he]; ring
  unfold cross
  change ‖S L D (r+t)*S R D (r+t) * phase (-(n:ℝ)*(r+t)) - _‖ = _
  rw [←hmodel,←sub_mul,norm_mul,norm_phase,mul_one]

theorem pref_mono {u x : ℕ} (hu : u ≤ x) (r : ℝ) (A : ℂ) : prefixError u r A ≤ prefixError x r A := by
  unfold prefixError
  apply Finset.sup'_le
  intro k hk
  exact Finset.le_sup' (fun m => ‖∑ j ∈ range m, centerErrorTerm r A j‖) (Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega))

theorem point_approx {x Q q a u D : ℕ} {β E : ℝ} (hx : x ≤ 64*D*Q) (hu : 0<u) (hux : u≤x)
    (hq : 0<q) (hqQ : q≤Q) (hβ : |β| ≤ blockWidth D Q q) (hE0 : 0≤E)
    (hE : prefixError x ((a:ℝ)/q) (unitMean q a) ≤ q*E) :
      ‖primeSum u ((a:ℝ)/q+β) - unitMean q a*kernel u β‖ ≤ 500*(Q:ℝ)^2*E := by
  have hD : 0 < (D:ℝ) := by exact_mod_cast (show 0<D by by_contra! h; rw [show D=0 by omega,mul_zero,zero_mul] at hx; omega)
  have hqR : 0 < (q:ℝ) := by exact_mod_cast hq
  have huR : 0 < (u:ℝ) := by exact_mod_cast hu
  have hQ : (0:ℝ)≤Q := by positivity
  have huD : (u:ℝ) ≤ 64*D*Q := by exact_mod_cast (show u≤64*D*Q by omega)
  have hβ' : |β| ≤ ((64*Q^2:ℕ):ℝ)/((q:ℝ)*u) := by
    apply hβ.trans
    unfold blockWidth
    rw [div_le_div_iff₀ (mul_pos hqR hD) (mul_pos hqR huR), Nat.cast_mul, Nat.cast_ofNat,Nat.cast_pow]
    linarith only [mul_le_mul_of_nonneg_left huD (mul_nonneg hQ hqR.le)]
  have hr := Polylog.rational_arc_error (a:=a) hu hq hβ'
  calc
    _ ≤ ((q:ℝ)*E)*(1+2*Real.pi*(((64*Q^2:ℕ):ℝ)/q)) :=
      hr.trans (mul_le_mul_of_nonneg_right ((pref_mono hux _ _).trans hE) (by positivity))
    _ = E*((q:ℝ)+128*Real.pi*Q^2) := by push_cast; field_simp; ring
    _ ≤ _ := by
      have hq' : (q:ℝ) ≤ Q := by exact_mod_cast hqQ
      have hqq : (Q:ℝ) ≤ (Q:ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) Q
      have hpi := mul_le_mul_of_nonneg_right (le_of_lt Real.pi_lt_d2) (sq_nonneg (Q:ℝ))
      calc
        _ ≤ E*(500*Q^2) := mul_le_mul_of_nonneg_left (by linarith) hE0
        _ = _ := by ring

theorem unitMean_norm (q a : ℕ) (hq : 0 < q) : ‖unitMean q a‖ ≤ 1 := by
  let U := (range q).filter (fun r => r.Coprime q)
  have hcard : U.card = q.totient := by
    rw [Nat.totient_eq_card_coprime]
    have h : U = (range q).filter (fun r => q.Coprime r) := by ext k; simp [U, Nat.coprime_comm]
    rw [h]
  have hφ : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  unfold unitMean
  rw [norm_div, Complex.norm_natCast, div_le_one hφ]
  refine (norm_sum_le _ _).trans ?_
  change ∑ r ∈ U, ‖phase ((r : ℝ) * ((a : ℝ) / q))‖ ≤ _
  simp only [phase, Complex.norm_exp_ofReal_mul_I, sum_const, nsmul_eq_mul, mul_one, hcard, le_refl]

end
end BulkCircle
end

section
open Finset Filter MeasureTheory
namespace BulkCircle
open GoldbachMajorArc
noncomputable section

theorem pw_pos (k : ℕ) : 0 ≤ primeWeight k := by
  unfold primeWeight; split <;> rename_i h
  · exact Real.log_nonneg (by exact_mod_cast h.one_le)
  · rfl

theorem norm_primeSum_le (k : ℕ) (t : ℝ) : ‖primeSum k t‖ ≤ 2*(k:ℝ) := by
  have hsum : ∑ j ∈ range (k+1), primeWeight j = Chebyshev.theta k := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, Nat.primesLE_eq_filter_range, sum_filter]; rfl
  calc
    _ ≤ ∑ j ∈ range (k+1), primeWeight j := (norm_sum_le _ _).trans (sum_le_sum (fun j _ => by
      rw [norm_mul, norm_phase, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pw_pos j)]))
    _ ≤ _ := by
      rw [hsum]
      have h4 : Real.log (4:ℝ) ≤ 2 := by rw [show (4:ℝ)=2^2 by norm_num, Real.log_pow]; norm_num; linarith [Real.log_two_lt_d9]
      exact (Chebyshev.theta_le_log4_mul_x (by positivity)).trans (mul_le_mul_of_nonneg_right h4 (by positivity))

theorem norm_kernel_le (k : ℕ) (t : ℝ) : ‖kernel k t‖ ≤ (k:ℝ)+1 := by
  unfold kernel; apply (norm_sum_le _ _).trans; simp [norm_phase]


theorem point_squared {x Q q a L R D : ℕ} {β E : ℝ} (hx : x≤64*D*Q) (hL : 0<L) (hux : L+D+1≤x)
    (hR : 0<R) (hur : R+D+1≤x)
    (hq : 0<q) (hqQ : q≤Q) (hβ : |β| ≤ blockWidth D Q q) (hE0 : 0≤E)
    (hE : prefixError x ((a:ℝ)/q) (unitMean q a) ≤ q*E) :
    ‖S L D ((a:ℝ)/q+β)*S R D ((a:ℝ)/q+β) -
      (unitMean q a*U L D β)*(unitMean q a*U R D β)‖ ≤ 8000*(x:ℝ)*Q^2*E := by
  let r := (a:ℝ)/q+β
  let A := unitMean q a
  have small (i : ℕ) (hi : 0 < i) (hix : i+D+1≤x) :
      ‖S i D r-A*U i D β‖ ≤ 1000*(Q:ℝ)^2*E := by
    have he : S i D r-A*U i D β = (primeSum (i+D+1) r-A*kernel (i+D+1) β) -
        (primeSum i r-A*kernel i β) := by unfold S U; ring
    rw [he]
    apply (norm_sub_le ..).trans
    have h1 := point_approx (a:=a) hx (by omega : 0 < i+D+1) hix hq hqQ hβ hE0 hE
    have h2 := point_approx (a:=a) hx hi (by omega : i≤x) hq hqQ hβ hE0 hE
    change ‖primeSum (i+D+1) r-A*kernel (i+D+1) β‖ ≤ _ at h1
    change ‖primeSum i r-A*kernel i β‖ ≤ _ at h2
    linarith
  have hS : ‖S R D r‖ ≤ 4*(x:ℝ) := (norm_sub_le ..).trans (by
    linarith only [norm_primeSum_le (R+D+1) r,norm_primeSum_le R r,
      show ((R+D+1:ℕ):ℝ) ≤ x by exact_mod_cast hur,
      show (R:ℝ) ≤ x by exact_mod_cast (show R≤x by omega)])
  have hU : ‖U L D β‖ ≤ 4*(x:ℝ) := (norm_sub_le ..).trans (by
    linarith only [norm_kernel_le (L+D+1) β,norm_kernel_le L β,
      show ((L+D+1:ℕ):ℝ) ≤ x by exact_mod_cast hux,
      show (L:ℝ) ≤ x by exact_mod_cast (show L≤x by omega),
      show (1:ℝ)≤x by exact_mod_cast (show 1≤x by omega)])
  have hmodel : ‖A * U L D β‖ ≤ 4*(x:ℝ) := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (unitMean_norm q a hq)).trans hU
  change ‖S L D r * S R D r - (A*U L D β)*(A*U R D β)‖ ≤ _
  rw [show S L D r * S R D r - (A*U L D β)*(A*U R D β) =
    (S L D r-A*U L D β)*S R D r + A*U L D β*(S R D r-A*U R D β) by ring]
  apply (norm_add_le ..).trans
  rw [norm_mul,norm_mul (A*U L D β)]
  exact (add_le_add (mul_le_mul (small L hL hux) hS (norm_nonneg _) (by positivity))
    (mul_le_mul hmodel (small R hR hur) (norm_nonneg _) (by positivity))).trans_eq (by ring)

theorem total_squared {x Q L R D : ℕ} (hx : x≤64*D*Q) (hL : 0<L) (hux : L+D+1≤x) (hR : 0<R) (hur : R+D+1≤x) (hQ : 1≤Q)
    {E : ℝ} (hE0 : 0≤E) (hE : ∀ q a : ℕ, 0<q → q≤Q → prefixError x ((a:ℝ)/q) (unitMean q a) ≤ q*E) :
    (∑ q ∈ Icc 1 Q, ∑ a ∈ range (q+1), ∫ β in -(blockWidth D Q q)..blockWidth D Q q,
      ‖S L D ((a:ℝ)/q+β)*S R D ((a:ℝ)/q+β)-(unitMean q a*U L D β)*(unitMean q a*U R D β)‖) ≤ 2048000*(Q:ℝ)^6*E := by
  let B := 1024000*(Q:ℝ)^4*E
  have hQr : (1:ℝ)≤Q := by exact_mod_cast hQ
  have hb : 0≤B := by dsimp [B]; positivity
  have hD : 0<(D:ℝ) := by exact_mod_cast (show 0<D by by_contra! h; rw [show D=0 by omega,mul_zero,zero_mul] at hx; omega)
  have hxr : (x:ℝ)≤64*D*Q := by exact_mod_cast hx
  have hf (q a : ℕ) : Continuous (fun β => ‖S L D ((a:ℝ)/q+β)*S R D ((a:ℝ)/q+β)-(unitMean q a*U L D β)*(unitMean q a*U R D β)‖) := by
    unfold S U primeSum kernel phase; fun_prop
  have each (q a : ℕ) (hq : 0<q) (hqq : q≤Q) :
      (∫ β in -(blockWidth D Q q)..blockWidth D Q q, ‖S L D ((a:ℝ)/q+β)*S R D ((a:ℝ)/q+β)-(unitMean q a*U L D β)*(unitMean q a*U R D β)‖) ≤ B := by
    let W := blockWidth D Q q
    let K := 8000*(x:ℝ)*Q^2*E
    have hw : 0≤W := by unfold W blockWidth; positivity
    have hsmall : W ≤ (Q:ℝ)/D := by
      apply div_le_div_of_nonneg_left (by positivity) hD
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (by exact_mod_cast hq : (1:ℝ) ≤ q) hD.le
    calc
      _ ≤ ∫ _ in -W..W, K := intervalIntegral.integral_mono_on (by linarith only [hw])
        ((hf q a).intervalIntegrable ..) intervalIntegrable_const
        (fun β hβ => point_squared hx hL hux hR hur hq hqq (abs_le.mpr hβ) hE0 (hE q a hq hqq))
      _ = 2*W*K := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ 2*((Q:ℝ)/D)*K := mul_le_mul_of_nonneg_right (by linarith only [hsmall]) (by dsimp [K]; positivity)
      _ ≤ B := by
        dsimp [K, B]
        field_simp
        linarith only [mul_le_mul_of_nonneg_right hxr hE0]
  calc
    _ ≤ ∑ _q ∈ Icc 1 Q, ((Q:ℝ)+1)*B := by
      apply sum_le_sum; intro q hq
      obtain ⟨hl,hr⟩ := mem_Icc.mp hq
      calc
        _ ≤ ∑ _a ∈ range (q+1), B := sum_le_sum (fun a _ => each q a hl hr)
        _ = ((q:ℝ)+1)*B := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast (show q+1≤Q+1 by omega)) hb
    _ = (Q:ℝ)*(((Q:ℝ)+1)*B) := by simp
    _ ≤ (Q:ℝ)*((2*(Q:ℝ))*B) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hb) (by positivity)
    _ = _ := by dsimp [B]; ring

end
end BulkCircle
end

section
open Finset Filter MeasureTheory
namespace BulkCircle
open GoldbachMajorArc
open scoped Topology
noncomputable section

theorem major_error {x Q L R D n m : ℕ} (hx : x≤64*D*Q) (hL : 0<L) (hux : L+D+1≤x) (hR : 0<R) (hur : R+D+1≤x)
    (hn : n=m+(L+1)+(R+1)) (hsep : 2*Q^2<D) (hQ : 1≤Q) {E : ℝ} (hE0 : 0≤E)
    (hE : ∀ q a : ℕ, 0<q → q≤Q → prefixError x ((a:ℝ)/q) (unitMean q a) ≤ q*E) :
    anchoredModel D Q n m - (GoldbachBlockGeometry.majorContribution Q D (cross L R D n)).re ≤ 2048000*(Q:ℝ)^6*E := by
  let C (q a : ℕ) := unitMean q a ^ 2 * phase (-(n:ℝ)*GoldbachBlockGeometry.center q a)
  let K := GoldbachEstermannKernel.twisted D m
  have hC : C 1 0 = C 1 1 := by
    have hu (a : ℕ) : unitMean 1 a = 1 := by rw [unitMean_eq_ram (by simp),ram_one]; simp
    have hz : phase 0 = 1 := by simp [phase]
    have hint : phase (-(n:ℝ)) = 1 := by
      unfold phase; convert Complex.exp_int_mul_two_pi_mul_I (-(n:ℤ)) using 2
      push_cast; ring
    simp [C,hu,GoldbachBlockGeometry.center,hz,hint]
  have hF : Continuous (cross L R D n) := by unfold cross S primeSum phase; fun_prop
  have hK : Continuous K := by
    unfold K GoldbachEstermannKernel.twisted GoldbachEstermannKernel.kernel GoldbachEstermannKernel.phase
    fun_prop
  have h := GoldbachBlockGeometry.major_error (cross L R D n) K hF hK C hC hsep
  have hcoef (q : ℕ) : (∑ a ∈ (range q).filter (fun a => a.Coprime q), C q a) = coefficient q n :=
    sum_centers_eq_coefficient q n
  simp_rw [hcoef] at h
  let model := ∑ q ∈ Icc 1 Q, coefficient q n *
    ∫ β in -(blockWidth D Q q)..blockWidth D Q q, GoldbachEstermannKernel.twisted D m β
  have ht (q a : ℕ) (t : ℝ) : ‖cross L R D n (GoldbachBlockGeometry.center q a + t)-C q a*K t‖ =
      ‖S L D ((a:ℝ)/q+t)*S R D ((a:ℝ)/q+t)-(unitMean q a*U L D t)*(unitMean q a*U R D t)‖ := remove_phase q a L R D n m hn t
  simp_rw [ht] at h
  have hr := Complex.re_le_norm (model - GoldbachBlockGeometry.majorContribution Q D (cross L R D n))
  rw [Complex.sub_re,norm_sub_rev] at hr
  rw [←anchoredModel_real D Q n m]
  change model.re-_ ≤ _
  exact hr.trans (h.trans (total_squared hx hL hux hR hur hQ hE0 hE))

theorem eventually_major (B : ℕ) (hB : 0<B) :
    ∀ᶠ x : ℕ in atTop, ∀ L R D n m : ℕ, x≤64*D*Polylog.cutoff B x → 0<L → L+D+1≤x → 0<R → R+D+1≤x →
      n=m+(L+1)+(R+1) → Even n → m≤D →
      let Q := Polylog.cutoff B x
      2*Q^2<D → 4*Real.sqrt Q*((D:ℝ)-m) ≤ (D:ℝ)/1000 →
      (D:ℝ)/90 ≤ (GoldbachBlockGeometry.majorContribution Q D (cross L R D n)).re := by
  obtain ⟨M,hM,hpre⟩ := Polylog.uniform_prefix_error B (B*7) hB
  let C : ℝ := 2048000*(4^B)^7
  have hlim := (Polylog.envelope_saving B (B*7) M).const_mul C
  simp only [mul_zero] at hlim
  filter_upwards [hpre,hlim.eventually_lt_const (by norm_num : (0:ℝ)<1/(64*1000)),eventually_ge_atTop (2:ℕ)] with x hpre herr hx2
  intro L R D n m hx hL hux hR hur hn he hm Q hsep hshort
  have hQr : 1≤Q := pow_pos (Nat.log_pos (by decide : 1<2) (by omega : 2≤x+2)) _
  have hD : 0<D := by omega
  let env := Polylog.errorEnvelope B (B*7) M x
  have hE : 0 ≤ env := by unfold env Polylog.errorEnvelope; positivity
  have hact := major_error hx hL hux hR hur hn hsep hQr hE hpre
  have hmodel := anchoredModel_floor D Q n m hD hQr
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
  linarith only [hsm,hact,hmodel,hshort]

end
end BulkCircle
end

#print axioms BulkCircle.eventually_major
section
/- The finite Parseval proof below is adapted from Clrs17’s L-goldbach-continuous-parseval,
   PR #138, commit 5ab2bcbb94ec2a8224686cc2cf35f1736f882a64 (Apache-2.0).
   https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/138
   The application after the finite Parseval helper is new. -/

open scoped BigOperators ComplexConjugate

private noncomputable def parsevalPhase (t : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

namespace WindowBessel

private theorem finiteParseval :
    let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I); let S := fun (n : ℕ) (w : ℕ → ℝ) (t : ℝ) => Finset.sum (Finset.range (n+1)) (fun k => (w k:ℂ)*E ((k:ℝ)*t)); ∀ n w, intervalIntegral (fun t => ‖S n w t‖^2) (0:ℝ) 1 MeasureTheory.volume = Finset.sum (Finset.range (n+1)) (fun k => (w k)^2) := by
  dsimp only
  intro n w
  let T := Finset.range (n + 1)
  let S : ℝ → ℂ := fun t => ∑ k ∈ T, (w k : ℂ) * parsevalPhase ((k : ℝ) * t)
  let z : ℝ → ℂ := fun t => ∑ k ∈ T, ∑ j ∈ T,
    ((w k : ℂ) * (w j : ℂ)) * parsevalPhase (((j : ℝ) - (k : ℝ)) * t)
  change intervalIntegral (fun t => ‖S t‖ ^ 2) (0 : ℝ) 1 MeasureTheory.volume = _
  have hphase_mul : ∀ x y : ℝ, parsevalPhase (x + y) = parsevalPhase x * parsevalPhase y := by
    intro x y
    unfold parsevalPhase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hphase_cont : Continuous parsevalPhase := by
    unfold parsevalPhase
    fun_prop
  have hphase_exp : ∀ m : ℤ, Complex.exp (2 * (Real.pi : ℂ) * (m : ℂ) * Complex.I) = 1 := by
    intro m
    have h : 2 * (Real.pi : ℂ) * (m : ℂ) * Complex.I =
        (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by ring
    rw [h, Complex.exp_int_mul_two_pi_mul_I]
  have hphase_one : ∀ m : ℤ, parsevalPhase (m : ℝ) = 1 := by
    intro m
    unfold parsevalPhase
    have h : (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) =
        2 * (Real.pi : ℂ) * (m : ℂ) * Complex.I := by
      push_cast
      ring
    rw [h, hphase_exp m]
  have hphase_conj : ∀ x : ℝ, conj (parsevalPhase x) = parsevalPhase (-x) := by
    intro x
    unfold parsevalPhase
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  have horth : ∀ m : ℤ, intervalIntegral (fun t : ℝ => parsevalPhase ((m : ℝ) * t))
      (0 : ℝ) 1 MeasureTheory.volume = if m = 0 then 1 else 0 := by
    intro m
    have hrewrite : intervalIntegral (fun t : ℝ => parsevalPhase ((m : ℝ) * t))
        (0 : ℝ) 1 MeasureTheory.volume =
        ∫ t in (0 : ℝ)..1, Complex.exp ((((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) * (t : ℂ)) := by
      refine intervalIntegral.integral_congr (fun t _ => ?_)
      unfold parsevalPhase
      congr 1
      push_cast
      ring
    rw [hrewrite]
    by_cases hm : m = 0
    · subst hm
      simp
    · have hmr : (m : ℝ) ≠ 0 := by
        intro hzero
        exact hm (by exact_mod_cast hzero)
      have h1 : (2 * Real.pi * (m : ℝ)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hmr
      have hc : (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) ≠ 0 := by
        have h2 : ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) ≠ 0 := by
          simpa [Complex.ofReal_eq_zero] using h1
        exact mul_ne_zero h2 Complex.I_ne_zero
      have hval : Complex.exp ((((2 * Real.pi * (m : ℝ) : ℝ) : ℂ)) * Complex.I) = 1 := by
        have hone := hphase_one m
        simpa only [parsevalPhase] using hone
      rw [integral_exp_mul_complex hc]
      simp [hphase_exp m, hm]
  have hint_single : ∀ (c : ℂ) (a : ℝ),
      IntervalIntegrable (fun t : ℝ => c * parsevalPhase (a * t)) MeasureTheory.volume (0 : ℝ) 1 := by
    intro c a
    exact (continuous_const.mul (hphase_cont.comp (by fun_prop))).intervalIntegrable (0 : ℝ) 1
  have hpoint : ∀ t : ℝ, (Complex.normSq (S t) : ℂ) = z t := by
    intro t
    rw [Complex.normSq_eq_conj_mul_self]
    dsimp only [S, z]
    rw [map_sum, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    apply Finset.sum_congr rfl
    intro j hj
    simp only [map_mul, Complex.conj_ofReal, hphase_conj]
    have hmul : parsevalPhase (-((k : ℝ) * t)) * parsevalPhase ((j : ℝ) * t) =
        parsevalPhase (((j : ℝ) - (k : ℝ)) * t) := by
      rw [← hphase_mul]
      congr 1
      ring
    calc
      ((w k : ℂ) * parsevalPhase (-((k : ℝ) * t))) *
          ((w j : ℂ) * parsevalPhase ((j : ℝ) * t)) =
          ((w k : ℂ) * (w j : ℂ)) *
            (parsevalPhase (-((k : ℝ) * t)) * parsevalPhase ((j : ℝ) * t)) := by ring
      _ = ((w k : ℂ) * (w j : ℂ)) * parsevalPhase (((j : ℝ) - (k : ℝ)) * t) := by
        rw [hmul]
  have hint_z : IntervalIntegrable z MeasureTheory.volume (0 : ℝ) 1 := by
    dsimp only [z]
    exact (continuous_finsetSum _ (fun k _ => continuous_finsetSum _
      (fun j _ => continuous_const.mul (hphase_cont.comp (by fun_prop))))).intervalIntegrable (0 : ℝ) 1
  have hmain : intervalIntegral z (0 : ℝ) 1 MeasureTheory.volume =
      ((∑ k ∈ T, (w k) ^ 2 : ℝ) : ℂ) := by
    dsimp only [z]
    have houter (k : ℕ) (hk : k ∈ T) : IntervalIntegrable (fun t : ℝ => ∑ j ∈ T,
        ((w k : ℂ) * (w j : ℂ)) * parsevalPhase (((j : ℝ) - (k : ℝ)) * t))
        MeasureTheory.volume (0 : ℝ) 1 := by
      exact (continuous_finsetSum _ (fun j _ => continuous_const.mul
        (hphase_cont.comp (by fun_prop)))).intervalIntegrable (0 : ℝ) 1
    rw [intervalIntegral.integral_finsetSum houter]
    have hstep : ∀ k ∈ T, intervalIntegral (fun t : ℝ => ∑ j ∈ T,
        ((w k : ℂ) * (w j : ℂ)) * parsevalPhase (((j : ℝ) - (k : ℝ)) * t))
        (0 : ℝ) 1 MeasureTheory.volume = ∑ j ∈ T,
        ((w k : ℂ) * (w j : ℂ)) * (if ((j : ℤ) - (k : ℤ)) = 0 then 1 else 0) := by
      intro k hk
      rw [intervalIntegral.integral_finsetSum (fun j _ =>
        hint_single ((w k : ℂ) * (w j : ℂ)) (((j : ℝ) - (k : ℝ))))]
      apply Finset.sum_congr rfl
      intro j hj
      rw [intervalIntegral.integral_const_mul]
      congr 1
      have hm : ((j : ℝ) - (k : ℝ)) = (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) := by
        push_cast
        ring
      simp_rw [hm]
      rw [horth]
    calc
      (∑ k ∈ T, intervalIntegral (fun t : ℝ => ∑ j ∈ T,
          ((w k : ℂ) * (w j : ℂ)) * parsevalPhase (((j : ℝ) - (k : ℝ)) * t))
          (0 : ℝ) 1 MeasureTheory.volume) =
          ∑ k ∈ T, ∑ j ∈ T, ((w k : ℂ) * (w j : ℂ)) *
            (if ((j : ℤ) - (k : ℤ)) = 0 then 1 else 0) := Finset.sum_congr rfl hstep
      _ = ((∑ k ∈ T, (w k) ^ 2 : ℝ) : ℂ) := by
        push_cast
        simp only [sub_eq_zero, Int.ofNat_inj]
        apply Finset.sum_congr rfl
        intro k hk
        simp [hk, pow_two]
  have hre : intervalIntegral (fun t => (z t).re) (0 : ℝ) 1 MeasureTheory.volume =
      (intervalIntegral z (0 : ℝ) 1 MeasureTheory.volume).re := by
    rw [intervalIntegral.intervalIntegral_eq_integral_uIoc,
      intervalIntegral.intervalIntegral_eq_integral_uIoc]
    simp only [show (0 : ℝ) ≤ 1 by norm_num, ite_true, one_smul]
    exact integral_re hint_z.def'
  calc
    intervalIntegral (fun t => ‖S t‖ ^ 2) (0 : ℝ) 1 MeasureTheory.volume =
        intervalIntegral (fun t => (z t).re) (0 : ℝ) 1 MeasureTheory.volume := by
      apply intervalIntegral.integral_congr
      intro t ht
      have hp := congrArg Complex.re (hpoint t)
      simpa only [Complex.ofReal_re, Complex.normSq_eq_norm_sq] using hp
    _ = (intervalIntegral z (0 : ℝ) 1 MeasureTheory.volume).re := hre
    _ = ∑ k ∈ T, (w k) ^ 2 := by rw [hmain]; exact Complex.ofReal_re _



end WindowBessel

/- The summation over integer frequencies uses Mathlib’s interval Parseval theorem
   hasSum_sq_fourierCoeffOn (Analysis/Fourier/AddCircle). -/

open MeasureTheory Filter

namespace WindowBessel

private theorem maskedBessel :
    let E (x : ℝ) := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I); let S (X : ℕ) (u : ℕ → ℝ) (t : ℝ) := ∑ k ∈ Finset.range (X+1), (u k : ℂ) * E ((k : ℝ)*t); ∀ (X M : ℕ) (u v : ℕ → ℝ) (A : Set ℝ), MeasurableSet A → (∑ m ∈ Finset.range M, ‖intervalIntegral (A.indicator (fun t => (S X u t * S X v t) * E (-(m : ℝ)*t))) (0 : ℝ) 1 MeasureTheory.volume‖^2) ≤ intervalIntegral (A.indicator (fun t => (‖S X u t‖^2 * ‖S X v t‖^2))) (0 : ℝ) 1 MeasureTheory.volume := by
  intro E S X M u v A hA
  let f := A.indicator (fun t => (S X u t * S X v t))
  let μ := volume.restrict (Set.Ioc (0:ℝ) 1)
  have hc : Continuous (fun t => (S X u t * S X v t)) := by dsimp [S,E]; fun_prop
  have hmem : MemLp f 2 μ := by
    apply MemLp.indicator hA.nullMeasurableSet
    apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).2
    exact ((hc.norm.pow 2).intervalIntegrable (μ := volume) 0 1).1
  have hcoeff (m : ℕ) : fourierCoeffOn zero_lt_one f (m:ℤ) =
      ∫ t in (0:ℝ)..1, A.indicator (fun t => (S X u t * S X v t) * E (-(m:ℝ)*t)) t := by
    rw [fourierCoeffOn_eq_integral, sub_zero, one_div_one, one_smul]
    apply intervalIntegral.integral_congr
    intro t _
    by_cases h : t ∈ A
    · simp only [f, Set.indicator_of_mem h, smul_eq_mul, fourier_coe_apply]
      rw [mul_comm]
      congr 2
      dsimp [E]
      push_cast
      ring
    · simp [f,h]
  let s : Finset ℤ := (Finset.range M).map ⟨Int.ofNat, fun _ _ h => Int.ofNat_inj.mp h⟩
  have hParse := hasSum_sq_fourierCoeffOn zero_lt_one hmem
  have hbound := sum_le_hasSum s (fun i _ => sq_nonneg ‖fourierCoeffOn zero_lt_one f i‖) hParse
  have hpoint (t : ℝ) : ‖f t‖^2 = A.indicator (fun t => (‖S X u t‖^2 * ‖S X v t‖^2)) t := by
    by_cases ht : t ∈ A
    · simp only [f,Set.indicator_of_mem ht,norm_mul,mul_pow]
    · simp [f, ht]
  simp only [s, Finset.sum_map, sub_zero, inv_one, one_smul, hpoint] at hbound
  change (∑ m ∈ Finset.range M, ‖fourierCoeffOn zero_lt_one f (m : ℤ)‖^2) ≤ _ at hbound
  simp_rw [hcoeff] at hbound
  exact hbound

end WindowBessel

open MeasureTheory Filter

namespace WindowBessel

theorem minorFourthMoment :
    let E (x : ℝ) := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I); let S (X : ℕ) (u : ℕ → ℝ) (t : ℝ) := ∑ k ∈ Finset.range (X+1), (u k : ℂ) * E ((k : ℝ)*t); ∀ (X M : ℕ) (u v : ℕ → ℝ) (A : Set ℝ) (U : ℝ), MeasurableSet A → 0 ≤ U → (∀ t ∈ Set.Icc (0 : ℝ) 1, t ∉ A → ‖S X v t‖ ≤ U) → (∑ m ∈ Finset.range M, ‖intervalIntegral (Aᶜ.indicator (fun t => (S X u t * S X v t) * E (-(m : ℝ)*t))) (0 : ℝ) 1 MeasureTheory.volume‖^2) ≤ U^2 * ∑ k ∈ Finset.range (X+1), (u k)^2 := by
  intro E S X M u v A U hA hU hsup
  have hc : Continuous (S X u) := by dsimp [S,E]; fun_prop
  have hv : Continuous (S X v) := by dsimp [S,E]; fun_prop
  have hfour : IntervalIntegrable (Aᶜ.indicator (fun t => (‖S X u t‖^2 * ‖S X v t‖^2))) volume 0 1 :=
    ⟨(((hc.norm.pow 2).mul (hv.norm.pow 2)).intervalIntegrable _ _).1.indicator hA.compl,
      (((hc.norm.pow 2).mul (hv.norm.pow 2)).intervalIntegrable _ _).2.indicator hA.compl⟩
  calc
    _ ≤ ∫ t in (0:ℝ)..1, Aᶜ.indicator (fun t => (‖S X u t‖^2 * ‖S X v t‖^2)) t :=
      maskedBessel X M u v Aᶜ hA.compl
    _ ≤ ∫ t in (0:ℝ)..1, U^2 * ‖S X u t‖^2 := by
      apply intervalIntegral.integral_mono_on zero_le_one hfour
        ((continuous_const.mul (hc.norm.pow 2)).intervalIntegrable _ _)
      intro t ht
      by_cases h : t ∈ Aᶜ
      · rw [Set.indicator_of_mem h]
        calc
          (‖S X u t‖^2 * ‖S X v t‖^2) = ‖S X v t‖ ^ 2 * ‖S X u t‖ ^ 2 := by ring
          _ ≤ U^2 * ‖S X u t‖^2 := by gcongr; exact hsup t ht h
      · rw [Set.indicator_of_notMem h]
        exact mul_nonneg (sq_nonneg U) (sq_nonneg _)
    _ = _ := by rw [intervalIntegral.integral_const_mul, finiteParseval X u]

end WindowBessel

/- The Fourier coefficient, arc measurability and indicator-splitting lemmas are adapted
from TranswarpDrive, goldbach-proofs PR #158 (Apache-2.0), commit
d03fe72a521e7e8e5e06447bc0bae3a1d34465d8. The unrestricted frequency below detects an exceptional integer. -/

open MeasureTheory

namespace WindowBessel.ExceptionalCoefficients

private noncomputable def E (x : ℝ) : ℂ := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

private lemma phase_add (u v : ℝ) : E (u + v) = E u * E v := by
  unfold E
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma fourier_mode (m : ℤ) :
    (∫ t in (0 : ℝ)..1, E ((m : ℝ) * t)) = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst m
    simp [E]
  let c : ℂ := (m : ℂ) * (2 * Real.pi * Complex.I)
  have he (t : ℝ) : E ((m : ℝ) * t) = Complex.exp (c * (t : ℂ)) := by
    unfold E c
    congr 1
    push_cast
    ring
  have hc : c ≠ 0 := by
    dsimp [c]
    exact mul_ne_zero (by exact_mod_cast hm)
      (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
  simp_rw [he]
  rw [integral_exp_mul_complex hc]
  simp [hm, c, Complex.exp_int_mul_two_pi_mul_I]


theorem product_coefficient (w v : ℕ → ℝ) (n Y : ℕ) :
    (∫ t in (0 : ℝ)..1, ((∑ k ∈ Finset.range (Y+1), (w k : ℂ)*E ((k : ℝ)*t)) *
      (∑ j ∈ Finset.range (Y+1), (v j : ℂ)*E ((j : ℝ)*t))) * E (-(n:ℝ)*t)) =
      ∑ k ∈ Finset.range (Y+1), if k ≤ n ∧ n-k ≤ Y then
        ((w k:ℂ)*(v (n-k):ℂ)) else 0 := by
  let I := Finset.range (Y+1)
  let term := fun (k j : ℕ) (t : ℝ) =>
    ((w k : ℂ) * (v j : ℂ)) * E (((((k : ℤ) + j - n) : ℤ) : ℝ) * t)
  have hcont (k j : ℕ) : Continuous (term k j) := by dsimp [term, E]; fun_prop
  have hpoint (t : ℝ) : ((∑ k ∈ I, (w k : ℂ) * E ((k : ℝ) * t)) * (∑ j ∈ I, (v j : ℂ) * E ((j : ℝ) * t))) * E (-(n : ℝ) * t) =
      ∑ k ∈ I, ∑ j ∈ I, term k j t := by
    simp only [Finset.sum_mul]
    simp only [Finset.mul_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun j _ => ?_))
    dsimp [term]
    push_cast
    rw [show ((k : ℝ) + j - n) * t = ((k : ℝ) * t + j * t) + -(n : ℝ) * t by ring,
      phase_add, phase_add]
    ring
  change (∫ t in (0:ℝ)..1, ((∑ k ∈ I, (w k : ℂ) * E ((k : ℝ) * t)) * (∑ j ∈ I, (v j : ℂ) * E ((j : ℝ) * t))) * E (-(n:ℝ)*t)) = _
  simp_rw [hpoint]
  rw [intervalIntegral.integral_finsetSum (fun k _ =>
    (continuous_finsetSum I (fun j _ => hcont k j)).intervalIntegrable _ _)]

  refine Finset.sum_congr rfl ?_
  intro k _
  rw [intervalIntegral.integral_finsetSum (fun j _ => (hcont k j).intervalIntegrable _ _)]
  simp only [term, intervalIntegral.integral_const_mul, fourier_mode]
  split
  · rename_i hk
    rw [Finset.sum_eq_single_of_mem (n-k) (show n-k ∈ I by
      exact Finset.mem_range.mpr (by omega))]
    · simp [show (k:ℤ)+↑(n-k:ℕ)-n=0 by omega]
    · intro j _ hj
      simp [show (k:ℤ)+j-n ≠ 0 by omega]
  · rename_i hk
    apply Finset.sum_eq_zero
    intro j hj
    have h := Finset.mem_range.mp hj
    simp [show (k:ℤ)+j-n ≠ 0 by omega]
/-- Split any interval-integrable complex coefficient at an arbitrary measurable set. -/
theorem indicator_integral_split {f : ℝ → ℂ} {s : Set ℝ} (hs : MeasurableSet s)
    {a b : ℝ} (hf : IntervalIntegrable f volume a b) :
    intervalIntegral (s.indicator f) a b volume +
      intervalIntegral (sᶜ.indicator f) a b volume = intervalIntegral f a b volume := by
  have hi {u : Set ℝ} (hu : MeasurableSet u) :
      IntervalIntegrable (u.indicator f) volume a b :=
    ⟨hf.1.indicator hu, hf.2.indicator hu⟩
  rw [← intervalIntegral.integral_add (hi hs) (hi hs.compl)]
  apply congrArg (fun g : ℝ → ℂ => intervalIntegral g a b volume)
  funext t
  by_cases ht : t ∈ s <;> simp [ht]


end WindowBessel.ExceptionalCoefficients
end
section
open Finset Filter MeasureTheory
namespace BulkCircle
open GoldbachMajorArc
noncomputable section

def ww (L D k : ℕ) := if L<k ∧ k≤L+D+1 then primeWeight k else 0
theorem pw_nonneg (k : ℕ) : 0≤primeWeight k := by
  unfold primeWeight; split <;> rename_i h
  · exact Real.log_nonneg (by exact_mod_cast h.one_le)
  · rfl

theorem as_mask (x L D : ℕ) (hx : L+D+1≤x) (t : ℝ) :
    S L D t = ∑ k ∈ range (x+1), (ww L D k:ℂ)*phase ((k:ℝ)*t) := by
  let A := range (L+D+1+1)
  let B := range (L+1)
  have hsub : B⊆A := range_subset_range.mpr (by omega)
  have hset : A \ B = (range (x+1)).filter (fun k => L<k ∧ k≤L+D+1) := by
    ext k; simp [A,B]; omega
  unfold S primeSum
  rw [←sum_sdiff_eq_sub hsub, hset, sum_filter]
  apply sum_congr rfl; intro k _
  by_cases h : L<k ∧ k≤L+D+1 <;> simp [ww,h]

theorem mask_energy (x L D : ℕ) : (∑ k ∈ range (x+1), (ww L D k)^2) ≤ ((x:ℝ)+1)*(Real.log x)^2 := by
  calc
    _ ≤ ∑ _k ∈ range (x+1), (Real.log x)^2 := by
      refine sum_le_sum fun k hk => ?_
      by_cases h : L<k ∧ k≤L+D+1 ∧ k.Prime
      · have hkx : (k:ℝ) ≤ x := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hk)
        rw [show ww L D k = Real.log k by simp [ww,primeWeight,h.1,h.2.1,h.2.2]]
        apply pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast h.2.2.one_le))
        exact Real.log_le_log (by exact_mod_cast h.2.2.pos) hkx
      · by_cases h1 : L<k ∧ k≤L+D+1
        · have hn : ¬ k.Prime := fun hp => h ⟨h1.1,h1.2,hp⟩
          simp [ww,primeWeight,h1,hn,sq_nonneg]
        · simp [ww,h1,sq_nonneg]
    _ = _ := by simp



def F (x : ℕ) := Nat.log 2 (x+2)
def length (x : ℕ) := x/(32*F x)
def left (x : ℕ) := 4*length x
lemma Fpos (x : ℕ) : 0 < F x := Nat.log_pos (by decide) (by omega)
lemma Fcap {x : ℕ} (hx : 2 ≤ x) : (F x:ℝ) ≤ 4*Real.log x := by
  simpa [F,Polylog.cutoff] using Polylog.cutoff_le_log 1 hx
lemma len_le (x : ℕ) : length x ≤ x/32 :=
  Nat.div_le_div_left (Nat.le_mul_of_pos_right _ (Fpos x)) (by decide)
def target (x : ℕ) := (Ico (x/2) (2*(x/2))).filter (fun n => Even n)
def good (x n : ℕ) := (range (x+1)).filter fun p =>
  left x < p ∧ p ≤ left x+length x+1 ∧ Nat.Prime p ∧ Nat.Prime (n-p)
noncomputable def holes (x : ℕ) := (target x).filter fun n =>
  ((good x n).card:ℝ) * (Real.log x)^2 ≤ (length x:ℝ)/100

theorem small_full {x L R D n : ℕ} (hux : L+D+1≤x) (hur : R+D+1≤x)
    (hL : L = left x) (hD : D = length x) (hn : n ∈ holes x) :
    (∫ t in (0:ℝ)..1, cross L R D n t).re ≤ (D:ℝ)/100 := by
  let f := fun k : ℕ => if k ≤ n ∧ n-k ≤ x then
    ((ww L D k:ℂ)*(ww R D (n-k):ℂ)) else 0
  have hf : (∫ t in (0:ℝ)..1, cross L R D n t) = ∑ k ∈ range (x+1), f k := by
    unfold cross
    simp_rw [as_mask _ _ _ hux,as_mask _ _ _ hur]
    exact WindowBessel.ExceptionalCoefficients.product_coefficient (ww L D) (ww R D) n x
  rw [hf,Complex.re_sum]
  have bound (A k : ℕ) (hx : k ≤ x) : 0 ≤ ww A D k ∧ ww A D k ≤ Real.log x := by
    have h0 : 1 ≤ x := by omega
    have hl := Real.log_nonneg (by exact_mod_cast h0 : (1:ℝ) ≤ x)
    unfold ww
    split
    · refine ⟨pw_nonneg _,?_⟩
      unfold primeWeight
      split
      · rename_i hp
        exact Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hx)
      · exact hl
    · exact ⟨le_rfl,hl⟩
  calc
    _ ≤ ∑ k ∈ range (x+1), if k ∈ good x n then (Real.log x)^2 else 0 := by
      apply sum_le_sum
      intro k hk
      unfold f
      split
      · rename_i hi
        rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_re,
          Complex.ofReal_im,Complex.ofReal_im,zero_mul,sub_zero]
        split
        · rw [sq]
          obtain ⟨hl,hu⟩ := bound L k (Nat.le_of_lt_succ (mem_range.mp hk))
          obtain ⟨hv,hw⟩ := bound R (n-k) hi.2
          exact mul_le_mul hu hw hv (hl.trans hu)
        · rename_i hg
          unfold ww primeWeight
          split_ifs <;> try simp
          exfalso
          apply hg
          apply mem_filter.mpr
          subst L D
          exact ⟨hk,by tauto⟩
      · rw [Complex.zero_re]
        split <;> positivity
    _ = ((good x n).card:ℝ) * (Real.log x)^2 := by
      rw [← sum_filter,show (range (x+1)).filter (fun k => k ∈ good x n) = good x n by
        ext k
        exact mem_filter.trans (and_iff_right_of_imp fun h => (mem_filter.mp h).1)]
      simp
    _ ≤ _ := by rw [hD]; exact (mem_filter.mp hn).2
theorem masked_count {x L R D M H : ℕ} {T : ℝ} {A : Set ℝ}
    (hux : L+D+1≤x) (hur : R+D+1≤x) (hL : L = left x) (hD : D = length x)
    (hA : MeasurableSet A) (hT : 0≤T)
    (hmajor : ∀ n∈(Ico (M-H) M) ∩ holes x, (D:ℝ)/90 ≤ (∫ t in (0:ℝ)..1, A.indicator (cross L R D n) t).re)
    (hminor : ∀ t∈Set.Icc (0:ℝ) 1, t∉A → ‖S R D t‖ ≤ T) :
    (((Ico (M-H) M) ∩ holes x).card:ℝ)*((D:ℝ)/1000)^2 ≤ T^2 * (((x:ℝ)+1)*(Real.log x)^2) := by
  let Tset := (Ico (M-H) M) ∩ holes x
  let minor (n : ℕ) := ∫ t in (0:ℝ)..1, Aᶜ.indicator (cross L R D n) t
  have hsub : Tset ⊆ range M := fun n hn => mem_range.mpr (mem_Ico.mp (mem_inter.mp hn).1).2
  have hf (n : ℕ) (hn : n∈Tset) : ((D:ℝ)/1000)^2 ≤ ‖minor n‖^2 := by
    have hfull := small_full hux hur hL hD (mem_inter.mp hn).2
    have hcont : Continuous (cross L R D n) := by unfold cross S primeSum phase; fun_prop
    have hsplit := (WindowBessel.ExceptionalCoefficients.indicator_integral_split hA (hcont.intervalIntegrable 0 1))
    have hRe := congrArg Complex.re hsplit
    rw [Complex.add_re] at hRe
    rw [← hRe] at hfull
    apply pow_le_pow_left₀ (by positivity)
    linarith only [hmajor n hn, hfull, Nat.cast_nonneg (α:=ℝ) D, (abs_le.mp (Complex.abs_re_le_norm (minor n))).1]
  have hmoment : (∑ n ∈ range M, ‖minor n‖^2) ≤ T^2 * ∑ k ∈ range (x+1), (ww L D k)^2 := by
    unfold minor cross
    simp_rw [as_mask _ _ _ hur] at hminor
    simp_rw [as_mask _ _ _ hux,as_mask _ _ _ hur]
    exact WindowBessel.minorFourthMoment x M (ww L D) (ww R D) A T hA hT hminor
  calc
    _ = ∑ _n ∈ Tset, ((D:ℝ)/1000)^2 := by simp [Tset]
    _ ≤ ∑ n ∈ Tset, ‖minor n‖^2 := sum_le_sum hf
    _ ≤ _ := (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)).trans
      (hmoment.trans (mul_le_mul_of_nonneg_left (mask_energy x L D) (sq_nonneg _)))

end
end BulkCircle
end
section
open Finset Filter MeasureTheory
open scoped Topology BigOperators
namespace BulkCircle
open GoldbachMajorArc
noncomputable section

def cut (e x : ℕ) : ℕ := Polylog.cutoff (2*e+36) x
def root (e x : ℕ) : ℕ := Polylog.cutoff (e+18) x
def block (e x : ℕ) : ℕ := x/(1000000*root (e+1) x)
theorem cut_sq (e x : ℕ) : cut e x=(root e x)^2 := by
  unfold cut root Polylog.cutoff
  rw [← pow_mul, show (e+18)*2 = 2*e+36 by ring]

theorem rpos (e x : ℕ) : 1 ≤ root e x :=
  pow_pos (Nat.log_pos (by decide : 1<2) (by omega : 2≤x+2)) _

set_option maxRecDepth 20000 in
theorem eventually_grid (e : ℕ) :
    ∀ᶠ x : ℕ in atTop, 1000000000*(root e x)^4 ≤ x := by
  have hlim : Tendsto (fun x : ℕ => (Real.log x)^(4*(e+18))/(x:ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_natCast, Real.rpow_one] using
      ((isLittleO_log_rpow_rpow_atTop ((4*(e+18):ℕ):ℝ) (by norm_num : (0:ℝ)<1)).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ)))
  have ht := hlim.const_mul (1000000000*(4:ℝ)^(4*(e+18)))
  simp only [mul_zero] at ht
  filter_upwards [ht.eventually_lt_const zero_lt_one, eventually_ge_atTop (2:ℕ)] with x h hx
  have hxR : (0:ℝ)<x := by exact_mod_cast (show 0<x by omega)
  change 1000000000*4^(4*(e+18))*((Real.log x)^(4*(e+18))/x)<1 at h
  rw [←mul_div_assoc,div_lt_one hxR] at h
  have hp := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) (root e x)) (Polylog.cutoff_le_log (e+18) hx) 4
  have same : (((4:ℝ)*Real.log x)^(e+18))^4 = (4:ℝ)^(4*(e+18)) * (Real.log x)^(4*(e+18)) := by
    rw [← pow_mul, mul_pow, show (e+18)*4 = 4*(e+18) by ring]
  rw [same] at hp
  exact_mod_cast (show (1000000000:ℝ)*(root e x:ℝ)^4 ≤ x by linarith only [hp,h])


lemma root_succ (e x : ℕ) : root (e+1) x = root e x * F x := by
  unfold F root Polylog.cutoff
  rw [show e+1+18=e+18+1 by omega,pow_succ]

theorem grid_bounds (e x : ℕ) (hx : 1000000000*(root (e+1) x)^4 ≤ x) :
    0<block e x ∧ block e x≤x ∧ 100*block e x≤x ∧
    x/block e x+1 ≤ 3000000*root (e+1) x ∧ x≤64*length x*F x ∧
    2*(cut e x)^2<length x ∧
    4*Real.sqrt (cut e x)*((block e x:ℝ)+1) ≤ (length x:ℝ)/1000 := by
  let r := root (e+1) x
  have hr : 1≤r := rpos (e+1) x
  have hr4 : r ≤ r^4 := Nat.le_self_pow (by decide) r
  have hlarge : 1000000000*r ≤ x := (Nat.mul_le_mul_left _ hr4).trans hx
  let den := 1000000*r
  have hden : 0<den := by dsimp [den]; omega
  have hdenbig : 100≤den := by dsimp [den]; omega
  have hH : 1≤block e x := (Nat.le_div_iff_mul_le hden).mpr (by dsimp [den]; omega)
  have hdprod : block e x*den≤x := Nat.div_mul_le_self x den
  have hsmall : 100*block e x≤x := by
    rw [Nat.mul_comm]; exact (Nat.mul_le_mul_left _ hdenbig).trans hdprod
  have hcount : x/block e x+1 ≤ 3*den := by
    have lt := (Nat.div_lt_iff_lt_mul hden).mp (Nat.lt_succ_self (block e x))
    have hH2 : block e x+1 ≤ 2*block e x := by omega
    have hh := Nat.mul_le_mul_right den hH2
    have bound : x < (2*den)*block e x := by
      rw [show 2*den*block e x=2*block e x*den by ring]; exact lt_of_lt_of_le lt hh
    have := (Nat.div_lt_iff_lt_mul hH).mpr bound
    omega
  have hf := Fpos x
  have hfr : F x ≤ r := by
    unfold r
    rw [root_succ]
    exact Nat.le_mul_of_pos_left _ (rpos e x)
  have hsize : x≤64*length x*F x := by
    have hl := Nat.lt_mul_div_succ x (by positivity : 0 < 32*F x)
    change x < 32*F x*(length x+1) at hl
    rw [mul_add,mul_one,mul_assoc,mul_comm (F x) (length x)] at hl
    rw [mul_assoc]
    omega
  have hsep : 2*(cut e x)^2 < length x := by
    have hpow : (root e x)^4*F x ≤ r^4 := by
      unfold r
      rw [root_succ,mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)
    have hbig : 1000000000*((root e x)^4*F x) ≤ x :=
      (Nat.mul_le_mul_left _ hpow).trans hx
    rw [cut_sq,← pow_mul,show 2*2=4 by decide]
    by_contra! h
    have ha := Nat.mul_le_mul_right (F x) h
    rw [mul_assoc] at ha
    rw [mul_assoc] at hsize
    omega
  refine ⟨hH,Nat.div_le_self _ _,hsmall,?_,hsize,hsep,?_⟩
  · change x/block e x+1 ≤ 3000000*r
    dsimp [den] at hcount
    omega
  rw [cut_sq,Nat.cast_pow,Real.sqrt_sq (Nat.cast_nonneg _)]
  have htotal : 4000 * root e x * (block e x+1) ≤ length x := by
    apply le_of_mul_le_mul_right _ hf
    have hr' : 4000 * root e x * (block e x+1) * F x =
        4000 * (block e x*r + r) := by unfold r; rw [root_succ]; ring
    rw [hr']
    dsimp [den] at hdprod
    rw [mul_left_comm] at hdprod
    rw [mul_assoc] at hsize
    omega
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 1000)]
  have hreal : 4000*(root e x:ℝ)*((block e x:ℝ)+1) ≤ (length x:ℝ) := by exact_mod_cast htotal
  linarith only [hreal]

def start (x M : ℕ) := M - left x - length x - 2

theorem window_geometry {e x M : ℕ} (hx : 100≤x) (hD : 0 < length x) (hsmall : 100*block e x≤x)
    (hJ : ((Ico (M-block e x) M) ∩ holes x).Nonempty) :
    0 < left x ∧ left x + length x + 1 ≤ x ∧
    0<start x M ∧ start x M+length x+1≤x ∧ x≤4*start x M ∧
    ∀ n∈(Ico (M-block e x) M) ∩ holes x, ∃ m : ℕ,
      n=m+(left x+1)+(start x M+1) ∧ m≤length x ∧ length x-m≤block e x+1 := by
  obtain ⟨v,hv⟩ := hJ
  obtain ⟨hi,hh⟩ := mem_inter.mp hv
  have hvI := mem_Ico.mp hi
  have hvT := mem_Ico.mp (mem_filter.mp (mem_filter.mp hh).1).1
  have hblk : block e x ≤ length x := by
    unfold block length
    rw [root_succ,←mul_assoc]
    exact Nat.div_le_div_left (Nat.mul_le_mul_right _ (by have := rpos e x; omega)) (by have := Fpos x; positivity)
  have := len_le x
  dsimp [start,left]
  refine ⟨by omega,by omega,by omega,by omega,by omega,?_⟩
  intro n hn
  have hIn := mem_Ico.mp (mem_inter.mp hn).1
  refine ⟨n+length x-M,?_⟩
  omega
set_option maxHeartbeats 500000 in
theorem minor_window (e : ℕ) :
  ∀ᶠ x : ℕ in atTop, ∀ L D : ℕ, x≤4*L → 0<D → D≤L → L+D+1≤x →
    ∀ t∈Set.Icc (0:ℝ) 1, t∉GoldbachBlockGeometry.arcs (Polylog.cutoff (2*e+36) x) D →
      ‖S L D t‖ ≤ (2:ℝ)^(e+11)*x/(Real.log x)^(e+10) := by
  obtain ⟨N,hN⟩ := GoldbachEstermann.uniformMinorSum ((e+10:ℕ):ℝ) (by positivity)
  have he : 2*⌈((e+10:ℕ):ℝ)⌉₊+16 = 2*e+36 := by rw [Nat.ceil_natCast]; ring
  rw [he] at hN
  filter_upwards [eventually_ge_atTop (4*N+20)] with x hx
  intro L D hxL hD hDL hLx t ht hminor
  have hxpos : 0 < (x:ℝ) := by exact_mod_cast (show 0<x by omega)
  have hlog : 0 < Real.log x := Real.log_pos (by exact_mod_cast (show 1<x by omega))
  have single (u : ℕ) (hLu : L≤u) (hux : u≤x) :
      ‖primeSum u t‖ ≤ (2:ℝ)^(e+10)*x/(Real.log x)^(e+10) := by
    have hu4 : 4≤u := by omega
    have hu0 : 0 < (u:ℝ) := by exact_mod_cast (show 0<u by omega)
    have hl : 0 < Real.log u := Real.log_pos (by exact_mod_cast (show 1<u by omega))
    have hsq : x≤u^2 := by nlinarith only [hxL,hLu,hu4, Nat.mul_le_mul_left u hu4]
    have hlog2 : Real.log x ≤ 2*Real.log u := by
      have := Real.log_le_log hxpos (show (x:ℝ) ≤ (u:ℝ)^2 by exact_mod_cast hsq)
      simpa only [Real.log_pow,Nat.cast_ofNat] using this
    have hcap : Polylog.cutoff (2*e+36) u ≤ Polylog.cutoff (2*e+36) x :=
      Nat.pow_le_pow_left (Nat.log_mono_right (by omega)) _
    have hoff : t ∉ GoldbachBlockGeometry.arcs (Polylog.cutoff (2*e+36) u) u := by
      rintro ⟨q,a,hq,hqu,har,hcop,hβ⟩
      apply hminor
      refine ⟨q,a,hq,hqu.trans hcap,har,hcop,hβ.trans ?_⟩
      change ((Polylog.cutoff (2*e+36) u):ℝ)/((q:ℝ)*u) ≤ ((Polylog.cutoff (2*e+36) x):ℝ)/((q:ℝ)*D)
      have hDr : (0:ℝ)<D := by exact_mod_cast hD
      have hqr : (0:ℝ)<q := by exact_mod_cast hq
      apply div_le_div₀ (by positivity) (by exact_mod_cast hcap) (by positivity) (by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact_mod_cast (hDL.trans hLu))
    have hh := (hN u (by omega) t ht hoff).2
    change ‖primeSum u t‖ ≤ (u:ℝ)*(Real.log u)^(-((e+10:ℕ):ℝ)) at hh
    rw [Real.rpow_neg hl.le, show (Real.log u)^((e+10:ℕ):ℝ) = (Real.log u)^(e+10) from Real.rpow_natCast _ _, ←div_eq_mul_inv] at hh
    apply hh.trans
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hp := pow_le_pow_left₀ hlog.le hlog2 (e+10)
    rw [mul_pow] at hp
    calc
      _ ≤ (x:ℝ)*((2:ℝ)^(e+10)*(Real.log u)^(e+10)) := mul_le_mul (by exact_mod_cast hux) hp (by positivity) hxpos.le
      _ = _ := by ring
  have h1 := single (L+D+1) (by omega) hLx
  have h2 := single L (by omega) (by omega)
  refine (norm_sub_le ..).trans ((add_le_add h1 h2).trans_eq ?_)
  have key : (2:ℝ)^(e+11) = (2:ℝ)^(e+10) + (2:ℝ)^(e+10) := by
    rw [show e+11 = (e+10)+1 by ring, pow_succ]; ring
  rw [key]; ring

private theorem count_algebra (e : ℕ) (x d l c y : ℝ) (hx : 1≤x) (hl : 0<l)
    (hy : 0≤y) (hd : x≤64*d)
    (h : y*(d/1000)^2 ≤ (c*x/l^(e+10))^2*((x+1)*l^2)) :
    y ≤ (2*64000^2*c^2)*x/l^(2*e+18) := by
  have hx0 : 0<x := by linarith
  have hd' : 0≤d := by linarith
  have hp : y*(x/64000)^2 ≤ (c*x/l^(e+10))^2*((x+1)*l^2) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith : x/64000 ≤ d/1000) 2) hy).trans h
  rw [le_div_iff₀ (by positivity)]
  have hmax := mul_le_mul_of_nonneg_right (by linarith : x+1≤2*x) (by positivity : 0 ≤ (64000:ℝ)^2*c^2)
  have hL : (l^(e+10))^2 = l^(2*e+18)*l^2 := by
    rw [← pow_mul, ← pow_add]; congr 1; ring
  field_simp at hp
  rw [hL] at hp
  have hpos : (0:ℝ) < l^2 := by positivity
  have h6 : y*l^(2*e+18) ≤ 64000^2*c^2*(x+1) := by
    have h5 : y*l^(2*e+18)*l^2 ≤ 64000^2*c^2*(x+1)*l^2 := by
      calc y*l^(2*e+18)*l^2 = y*(l^(2*e+18)*l^2) := by ring
        _ ≤ 64000^2*c^2*(x+1)*l^2 := hp
    exact le_of_mul_le_mul_right h5 hpos
  linarith only [h6, hmax]

def boundC (e : ℕ) : ℝ := 2*64000^2*(4*(2:ℝ)^((e+3)+11))^2

theorem fixed_block (e : ℕ) :
    ∀ᶠ x : ℕ in atTop, ∀ M : ℕ,
      ((((Ico (M-block (e+3) x) M) ∩ holes x).card:ℝ)) ≤ boundC e*x/(Real.log x)^(2*(e+2)+18) := by
  filter_upwards [eventually_grid (e+4), eventually_major (2*(e+3)+36) (by omega), minor_window (e+3),
    eventually_ge_atTop (100:ℕ)] with x hgrid hmaj hmin hx100
  intro M
  let T := (Ico (M-block (e+3) x) M) ∩ holes x
  by_cases hT : T.Nonempty
  · obtain ⟨hH,hHx,hsmall,hnum,hxD,hsep,hshort⟩ := grid_bounds (e+3) x hgrid
    let L := left x
    let R := start x M
    let D := length x
    let Q := cut (e+3) x
    have hD : 0<D := by omega
    obtain ⟨hl,hux,hr,hur,hxRg,freq⟩ := window_geometry hx100 hD hsmall hT
    have hxQ : x ≤ 64*D*Q := by
      refine hxD.trans (Nat.mul_le_mul_left _ ?_)
      exact Nat.le_self_pow (by omega : 2*(e+3)+36 ≠ 0) (F x)
    have hDR : D≤R := by have h := len_le x; unfold D; omega
    have hxR : (1:ℝ)≤x := by exact_mod_cast (show 1≤x by omega)
    have hlog : 0<Real.log x := Real.log_pos (by exact_mod_cast (show 1<x by omega))
    let A := GoldbachBlockGeometry.arcs Q D
    have hmajor (n : ℕ) (hn : n∈T) :
        (D:ℝ)/90 ≤ (∫ t in (0:ℝ)..1, A.indicator (cross L R D n) t).re := by
      obtain ⟨m,heq,hmd,hdm⟩ := freq n hn
      have he := (mem_filter.mp (mem_filter.mp (mem_inter.mp hn).2).1).2
      have hmd' : (D:ℝ) ≤ (block (e+3) x:ℝ)+1+m := by
        exact_mod_cast (show D ≤ block (e+3) x+1+m by omega)
      apply hmaj L R D n m hxQ hl hux hr hur heq he hmd hsep
      exact (mul_le_mul_of_nonneg_left (by linarith only [hmd'] : (D:ℝ)-m≤block (e+3) x+1) (by positivity)).trans hshort
    have hm := masked_count (A:=A) hux hur rfl rfl (GoldbachEstermann.measurable_block_arcs _ _)
      (by positivity : 0≤(2:ℝ)^((e+3)+11)*x/(Real.log x)^((e+3)+10)) hmajor (hmin R D hxRg hD hDR hur)
    have hf := Fcap (show 2 ≤ x by omega)
    apply count_algebra (e+2) x ((D:ℝ)*(F x:ℝ)) _ (4*(2:ℝ)^((e+3)+11)) _ hxR hlog
      (Nat.cast_nonneg _) (by rw [← mul_assoc]; exact_mod_cast hxD)
    calc
      _ = (((T.card:ℝ)*((D:ℝ)/1000)^2)*(F x:ℝ)^2) := by ring
      _ ≤ _ := (mul_le_mul hm (pow_le_pow_left₀ (Nat.cast_nonneg _) hf 2)
        (sq_nonneg _) (by positivity)).trans_eq (by
          rw [show (e+3)+10=(e+2)+10+1 by omega,pow_succ]
          field_simp
          ring)
  · have he := Finset.not_nonempty_iff_eq_empty.mp hT
    change (T.card:ℝ) ≤ _
    rw [he]; simp only [card_empty,Nat.cast_zero]
    have hlog : 0<Real.log x := Real.log_pos (by exact_mod_cast (show 1<x by omega))
    refine div_nonneg (mul_nonneg (by unfold boundC; positivity) (Nat.cast_nonneg _)) ?_
    exact pow_nonneg hlog.le _

theorem band_bound (e : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop,
    ((holes x).card : ℝ) * (Real.log x)^e ≤ C * x := by
  refine ⟨3000000*4^(e+4+18)*boundC e, by unfold boundC; positivity, ?_⟩
  filter_upwards [fixed_block e, eventually_grid (e+4), eventually_ge_atTop (100:ℕ)] with x hm hg hx100
  obtain ⟨hH,_,hsmall,hnum,_,_,_⟩ := grid_bounds (e+3) x hg
  have hI : (Ico (x/2) (2*(x/2))).filter (fun n => n∈holes x) = holes x := by
    ext n
    constructor
    · intro hn; exact (mem_filter.mp hn).2
    · intro hn; exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hn).1).1,hn⟩
  have short (M : ℕ) : (Ico (M-block (e+3) x) M).filter (fun n => n∈holes x) = (Ico (M-block (e+3) x) M) ∩ holes x := by
    ext n; simp
  have bound := GoldbachEstermann.dyadic_short_block_count (fun n => n∈holes x) hH (by omega : block (e+3) x ≤ x/2)
    (boundC e*x/(Real.log x)^(2*(e+2)+18)) (fun M _ _ => by rw [short]; exact hm M)
  rw [hI] at bound
  have hrat : (((x/2)/block (e+3) x+1:ℕ):ℝ) ≤ ((x/block (e+3) x+1:ℕ):ℝ) := by
    exact_mod_cast Nat.add_le_add_right (Nat.div_le_div_right (Nat.div_le_self x 2)) 1
  have hposB : 0 ≤ boundC e*x/(Real.log x)^(2*(e+2)+18) := by
    have hlog := Real.log_pos (by exact_mod_cast (show 1<x by omega) : (1:ℝ)<x)
    unfold boundC
    positivity
  replace bound := bound.trans (mul_le_mul_of_nonneg_right hrat hposB)
  have hlog : 0 < Real.log x := Real.log_pos (by exact_mod_cast (show 1<x by omega))
  have hfactor : ((x/block (e+3) x+1:ℕ):ℝ) ≤ (3000000*4^(e+4+18))*(Real.log x)^(e+4+18) := by
    have hnum' : ((x/block (e+3) x+1:ℕ):ℝ) ≤ 3000000*(root (e+4) x:ℝ) := by exact_mod_cast hnum
    have hc := Polylog.cutoff_le_log (e+4+18) (by omega : 2≤x)
    rw [mul_pow] at hc
    dsimp [root] at hnum'
    linarith only [hc, hnum']
  have hsplit : (Real.log x)^(2*(e+2)+18) = (Real.log x)^e * (Real.log x)^(e+4+18) := by
    rw [← pow_add]; congr 1; ring
  have key : ((holes x).card:ℝ) * (Real.log x)^e * (Real.log x)^(e+4+18) ≤
      (3000000*4^(e+4+18)*boundC e) * x * (Real.log x)^(e+4+18) := by
    calc ((holes x).card:ℝ) * (Real.log x)^e * (Real.log x)^(e+4+18)
        = ((holes x).card:ℝ) * (Real.log x)^(2*(e+2)+18) := by rw [hsplit]; ring
      _ ≤ (((x/block (e+3) x+1:ℕ):ℝ) * (boundC e*x/(Real.log x)^(2*(e+2)+18))) * (Real.log x)^(2*(e+2)+18) :=
          mul_le_mul_of_nonneg_right bound (pow_nonneg hlog.le _)
      _ = ((x/block (e+3) x+1:ℕ):ℝ) * (boundC e*x) := by
          have hne : (Real.log x)^(2*(e+2)+18) ≠ 0 := pow_ne_zero _ (ne_of_gt hlog)
          field_simp
      _ ≤ ((3000000*4^(e+4+18))*(Real.log x)^(e+4+18)) * (boundC e * x) := by
          exact mul_le_mul_of_nonneg_right hfactor (by unfold boundC; positivity)
      _ = (3000000*4^(e+4+18)*boundC e) * x * (Real.log x)^(e+4+18) := by ring
  have hpos : (0:ℝ) < (Real.log x)^(e+4+18) := pow_pos hlog _
  exact le_of_mul_le_mul_right key hpos

end
end BulkCircle
end

#print axioms BulkCircle.band_bound


end Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
