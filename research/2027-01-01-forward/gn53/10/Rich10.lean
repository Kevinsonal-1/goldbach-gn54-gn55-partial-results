import Abel10
-- GN53: specialize the local ninth-round BV source to the new dynamic bound.
-- ANT provenance and Apache-2.0 license in README.md and LICENSE.
namespace Barycenter.BV.Dynamic.Rich
open Filter Sifting Finset Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1024
open AnalyticNumberTheory.PrimeDistribution

lemma near {z x : ℕ} (hz : 1≤z) (h : z^221 ≤ x^10) : z^22 ≤ x := by
  apply le_of_pow_le_pow_left₀ (by decide : (10:ℕ)≠0) (Nat.zero_le _)
  rw [← pow_mul]
  exact (Nat.pow_le_pow_right hz (by decide : 22*10 ≤ 221)).trans h

lemma widest (B : ℝ) :
    ∀ᶠ x : ℕ in atTop, ∀ D : ℕ, D^221 ≤ x^10 →
      ((D^11:ℕ):ℝ) ≤ (x:ℝ)^(1/2:ℝ)/(log x)^B := by
  have hc := tendsto_natCast_atTop_atTop (R:=ℝ)
  have h := (isLittleO_log_rpow_rpow_atTop B (by norm_num : (0:ℝ)<(1/2)/221)).tendsto_div_nhds_zero
  filter_upwards [hc.eventually (h.eventually (gt_mem_nhds zero_lt_one)),
    eventually_ge_atTop (2:ℕ)] with x hh hx D hD
  have hx' : (1:ℝ)<x := by exact_mod_cast hx
  have hl : 0 < log x := log_pos hx'
  change (log x)^B / (x:ℝ)^((1/2)/221:ℝ) < 1 at hh
  rw [div_lt_one (by positivity)] at hh
  have hu : ((D^11:ℕ):ℝ) ≤ (x:ℝ)^(110/221:ℝ) := by
    apply le_of_pow_le_pow_left₀ (by decide : (221:ℕ)≠0) (by positivity)
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
    rw [pow_right_comm]
    rw [show 110=10*11 by decide,pow_mul (x:ℝ)]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hD : (D:ℝ)^221 ≤ (x:ℝ)^10) 11
  rw [le_div_iff₀ (by positivity)]
  refine (mul_le_mul hu hh.le (by positivity) (by positivity)).trans_eq ?_
  rw [← Real.rpow_add (by positivity)]
  norm_num

theorem wide_error :
    ∀ᶠ x : ℕ in atTop, ∀ z : ℕ, 1 ≤ z → z^221 ≤ x^10 →
      errsum x (z^11) (z^10) * (log x)^6 ≤ x := by
  obtain ⟨B,C,hC,h⟩ := bombieriVinogradov_theta (47:ℝ)
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [widest B,hg.eventually_ge_atTop 1,hg.eventually_ge_atTop (4*C*exp 544),
    eventually_ge_atTop (16:ℕ)] with x h₀ hl he hx z hd hD
  change 1 ≤ log x at hl
  change 4*C*exp 544 ≤ log x at he
  have hp : 0 < log x := by linarith
  have hd₀ : 1 ≤ z^11 := Nat.one_le_pow _ _ hd
  have hb := h (by exact_mod_cast (show 2 ≤ x by omega)) (by exact_mod_cast hd₀) (h₀ z hD)
  rw [Nat.floor_natCast,show (47:ℝ)=((47:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hb
  have hd' : z^11 ≤ x := (Nat.pow_le_pow_right hd (by decide : 11 ≤ 22)).trans (near hd hD)
  have hz : z^10 ≤ x := (Nat.pow_le_pow_right hd (by decide : 10 ≤ 22)).trans (near hd hD)
  have hc := (cs hx hl hz hd').trans (mul_le_mul_of_nonneg_right hb (by positivity))
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (by positivity)
  rw [mul_pow]
  refine le_trans (mul_le_mul_of_nonneg_right hc (sq_nonneg _)) ?_
  have h₁ := he.trans (show log x ≤ (log x)^2 by nlinarith)
  field_simp
  linarith [mul_le_mul_of_nonneg_left h₁ (sq_nonneg (x:ℝ))]


lemma adjusted :
    ∀ᶠ x : ℕ in atTop, ∀ z : ℕ, 16 ≤ z → z^221 ≤ x^10 →
      10^8*(cap*(log z)^4) * errsum x (z^11) (z^10) ≤ x := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [wide_error,hg.eventually_ge_atTop (10^8*cap)] with x he hh z hl hs
  have hc := cap_pos
  change 10^8*cap ≤ log x at hh
  have hz := (Nat.le_self_pow (by decide : (22:ℕ)≠0) z).trans (near (by omega) hs)
  have hl' : (1:ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
  have h₀ : 0 ≤ log z := Real.log_nonneg hl'
  have h₁ : log z ≤ log x := Real.log_le_log (by linarith) (by exact_mod_cast hz)
  have h₂ : 10^8*cap ≤ (log x)^2 := hh.trans (by nlinarith)
  have h₃ : 10^8*(cap*(log z)^4) ≤ (log x)^6 := by
    rw [← mul_assoc,show (6:ℕ)=2+4 by rfl,pow_add]
    exact mul_le_mul h₂ (pow_le_pow_left₀ h₀ h₁ _) (by positivity) (by positivity)
  have hp : 0 ≤ errsum x (z^11) (z^10) := sum_nonneg fun i _ => mul_nonneg (by positivity) (cut_pos _ _ _)
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left h₃ hp).trans (he z (by omega) hs)
def mediumSet (z : ℕ) := (z^10).primesLE \ z.primesLE
lemma mid_info {z l : ℕ} (hl : l∈mediumSet z) :
    Nat.Prime l ∧ z<l ∧ l ≤ z^10 := by
  obtain ⟨h,h'⟩ := mem_sdiff.mp hl
  obtain ⟨h,hp⟩ := Nat.mem_primesLE.mp h
  exact ⟨hp,lt_of_not_ge (fun he => h' (Nat.mem_primesLE.mpr ⟨he,hp⟩)),h⟩

lemma mid_sub {z : ℕ} (_hz : 1 ≤ z) : z.primesLE ⊆ (z^10).primesLE := by
  intro l hl
  obtain ⟨h,hp⟩ := Nat.mem_primesLE.mp hl
  exact Nat.mem_primesLE.mpr ⟨h.trans (Nat.le_self_pow (by decide : (10:ℕ) ≠ 0) z),hp⟩

structure Fits (X : Data) (z : ℕ) : Prop where
  ready : Ready X
  size : 10000 ≤ z
  level : z^11 ≤ X.D
  live : 0 < mass0 X z
  good : sharp X (z^10).primesLE
  control : Price X z ∧ (999/1000*base X z.primesLE 1 ≤ actual X z.primesLE 1 0 + remain X z.primesLE 1)
  error : 10000*remain X (z^10).primesLE 1 ≤ mass0 X z
  pnt : From z
  logLarge : 1000 ≤ log z

lemma square_all {u v D z : ℕ} {B : ℕ → Finset ℕ} (hz : 10000 ≤ z) (hv : z^22 ≤ v)
    (hc : ∀ d, (B d).card ≤ 3) :
    ∑ l∈mediumSet z, onRoot (system u v D B) z (l*l) ≤ 9*v*log v*(1/(z:ℝ)) := by
  let a := 2*(z/2)
  have he : a%2=0 := by unfold a; omega
  have ha : 14 ≤ a := by unfold a; omega
  have hb : z ≤ 2*a := by unfold a; omega
  have hs := square_sum (mediumSet z) ha he (fun _ h => (mid_info h).1)
    (fun i h => by have := (mid_info h).2.1; unfold a; omega)
  rw [← Rat.cast_le (K:=ℝ)] at hs
  push_cast at hs
  have ht := hs.trans (one_div_le_one_div_of_le (by positivity : 0 < (z:ℝ)) (by exact_mod_cast hb))
  have hh (i : ℕ) (hi : i∈mediumSet z) : i*i ≤ v := by
    have hh := (mid_info hi).2.2
    refine (Nat.mul_le_mul hh hh).trans ?_
    rw [← pow_add]
    exact (Nat.pow_le_pow_right (by omega) (by decide : 10+10 ≤ 22)).trans hv
  have hL := Real.log_nonneg (by exact_mod_cast (show 1≤v from le_trans (Nat.one_le_pow _ _ (by omega)) hv) : (1:ℝ) ≤ v)
  have hv' := sum_le_sum (s:=mediumSet z) fun i hi =>
    square_one (u:=u) (D:=D) (z:=z) (Nat.mul_pos (mid_info hi).1.pos (mid_info hi).1.pos)
      (hh i hi) (hc _)
  simp only [Nat.cast_mul,← mul_sum] at hv'
  exact hv'.trans (mul_le_mul_of_nonneg_left ht (by positivity))

def model (u v z : ℕ) (B : ℕ → Finset ℕ) := system u v (z^11) B

lemma loss {v z : ℕ} {X : Data} (hz : 10000 ≤ z) (hm : 0 < mass0 X z)
    (hh : (v:ℝ) ≤ 32*(cap*(log z)^4 * mass0 X z))
    (hsc : 10^10*cap*(log z)^5 ≤ (z:ℝ)) (hv : z^22 ≤ v) (hu : v ≤ z^23) :
    9*v*log v*(1/(z:ℝ)) ≤ mass0 X z/10000 := by
  have hv' : 0 < v := lt_of_lt_of_le (by positivity) hv
  have hl := Real.log_le_log (by positivity : 0<(v:ℝ)) (by exact_mod_cast hu : (v:ℝ) ≤ (z:ℝ)^23)
  rw [Real.log_pow,Nat.cast_ofNat] at hl
  have hL : 0 ≤ log v := Real.log_nonneg (by exact_mod_cast hv')
  have hc : 0 < cap := by linarith [cap_pos]
  have h₀ := mul_le_mul hh hl hL (by positivity)
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith [mul_le_mul_of_nonneg_right hsc hm.le,show 0 ≤ (z:ℝ)*mass0 X z by positivity]

theorem fits :
    ∀ᶠ z : ℕ in atTop, ∀ u v : ℕ, z^221 ≤ u^10 → u < v → v ≤ 32*(v-u) → v ≤ z^23 →
      ∀ B, simple B → Mild (model u v z B) (z^10).primesLE →
        Fits (model u v z B) z ∧
        ∑ l∈mediumSet z, onRoot (model u v z B) z (l*l) ≤ mass0 (model u v z B) z/10000 := by
  obtain ⟨a,ha⟩ := eventually_atTop.mp adjusted
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [price_eventual,scales,eventually_from,eventually_ge_atTop (10000:ℕ),
    hg.eventually_ge_atTop 1000,eventually_ge_atTop a] with z h₀ hsc hf hz hl h₁ u v hs hv len hu B hc ok
  let X := model u v z B
  let C := cap*(log z)^4
  have sub := mid_sub (show 1 ≤ z by omega)
  have h : Ready X := input hv.le _ _
  have hk : sharp X (z^10).primesLE := ⟨ok.1,fun i hi => rate_prime (ok.1 i hi).1 (hc i)⟩
  have hk' : sharp X z.primesLE := ⟨fun i hi => hk.1 i (sub hi),fun i hi => hk.2 i (sub hi)⟩
  have hm : (v:ℝ)-u ≤ C * mass0 X z := floor_mass h (by omega : 16 ≤ z)
    ⟨hk'.1,fun i hi => ok.2 i (sub hi)⟩
  have hs' := near (by omega) hs
  have hu' : a ≤ u := h₁.trans ((Nat.le_self_pow (by decide : (22:ℕ)≠0) z).trans hs')
  have h₂ := ha u hu' z (by omega) hs
  have h₃ := ha v (hu'.trans hv.le) z (by omega) (hs.trans (Nat.pow_le_pow_left hv.le 10))
  have h₄ : 10^8*C*remain X (z^10).primesLE 1 ≤ (v:ℝ)+u := by
    unfold X C model
    rw [rem_eq,mul_add]
    exact add_le_add h₃ h₂
  have h₅ : (v:ℝ) ≤ 32*((v:ℝ)-u) := by
    have : (v:ℝ)+32*u ≤ 32*v := by exact_mod_cast (show v+32*u ≤ 32*v by omega)
    linarith
  have hv' : (u:ℝ)<v := by exact_mod_cast hv
  have hpos : 0 < C := by
    have : 0 < cap := by linarith [cap_pos]
    have : 0 < log z := Real.log_pos (by exact_mod_cast (show 1<z by omega))
    unfold C
    positivity
  have hm' : 0 < mass0 X z := pos_of_mul_pos_right (by linarith : 0 < C*mass0 X z) hpos.le
  have er : 10000*remain X (z^10).primesLE 1 ≤ mass0 X z := by
    apply le_of_mul_le_mul_left _ hpos
    linarith
  refine ⟨⟨h,hz,le_rfl,hm',hk,h₀ X h hk' le_rfl,er,hf,hl⟩,?_⟩
  exact (square_all hz (hs'.trans hv.le) (fun d => (hc d).trans (by decide))).trans
    (loss hz hm' (h₅.trans (mul_le_mul_of_nonneg_left hm (by norm_num))) hsc (hs'.trans hv.le) hu)
def marks (B : ℕ → Finset ℕ) (z i : ℕ) (g : ℕ → ℕ) :=
  (mediumSet z).filter fun l => i%(g l) ∈ B (g l)

lemma swap (X : Data) (z : ℕ) (g : ℕ → ℕ) :
    (∑ i ∈ stock X z, (marks X.B z i g).card * X.f i) =
    ∑ l∈mediumSet z, onRoot X z (g l) := by
  simp only [onRoot,sum_filter]
  rw [sum_comm (s:=mediumSet z)]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  rfl


#print axioms fits
end
end Barycenter.BV.Dynamic.Rich
