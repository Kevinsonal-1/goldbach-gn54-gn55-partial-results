import Precision10
-- GN53: specialize the local ninth-round BV source to the new dynamic bound.
-- ANT provenance and Apache-2.0 license in README.md and LICENSE.
namespace Barycenter.BV.Dynamic
open Filter Sifting Finset Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1024
open AnalyticNumberTheory.PrimeDistribution
lemma widest (B : ℝ) :
    ∀ᶠ x : ℕ in atTop, ∀ D : ℕ, D^53 ≤ x →
      ((D^26:ℕ):ℝ) ≤ (x:ℝ)^(1/2:ℝ)/(log x)^B := by
  have hc := tendsto_natCast_atTop_atTop (R:=ℝ)
  have h := (isLittleO_log_rpow_rpow_atTop B (by norm_num : (0:ℝ)<(1/2)/53)).tendsto_div_nhds_zero
  filter_upwards [hc.eventually (h.eventually (gt_mem_nhds zero_lt_one)),
    eventually_ge_atTop (2:ℕ)] with x hh hx D hD
  have hx' : (1:ℝ)<x := by exact_mod_cast hx
  have hl : 0 < log x := log_pos hx'
  change (log x)^B / (x:ℝ)^((1/2)/53:ℝ) < 1 at hh
  rw [div_lt_one (by positivity)] at hh
  have hu : ((D^26:ℕ):ℝ) ≤ (x:ℝ)^(26/53:ℝ) := by
    apply le_of_pow_le_pow_left₀ (by decide : (53:ℕ)≠0) (by positivity)
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
    rw [pow_right_comm]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hD : (D:ℝ)^53 ≤ x) 26
  rw [le_div_iff₀ (by positivity)]
  refine (mul_le_mul hu hh.le (by positivity) (by positivity)).trans_eq ?_
  rw [← Real.rpow_add (by positivity)]
  norm_num

theorem wide_error :
    ∀ᶠ x : ℕ in atTop, ∀ z : ℕ, 1 ≤ z → z^53 ≤ x →
      errsum x (z^26) (z^18) * (log x)^6 ≤ x := by
  obtain ⟨B,C,hC,h⟩ := bombieriVinogradov_theta (47:ℝ)
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [widest B,hg.eventually_ge_atTop 1,hg.eventually_ge_atTop (4*C*exp 544),
    eventually_ge_atTop (16:ℕ)] with x h₀ hl he hx z hd hD
  change 1 ≤ log x at hl
  change 4*C*exp 544 ≤ log x at he
  have hp : 0 < log x := by linarith
  have hd₀ : 1 ≤ z^26 := Nat.one_le_pow _ _ hd
  have hb := h (by exact_mod_cast (show 2 ≤ x by omega)) (by exact_mod_cast hd₀) (h₀ z hD)
  rw [Nat.floor_natCast,show (47:ℝ)=((47:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hb
  have hd' : z^26 ≤ x := (Nat.pow_le_pow_right hd (by decide : 26 ≤ 53)).trans hD
  have hz : z^18 ≤ x := (Nat.pow_le_pow_right hd (by decide : 18 ≤ 53)).trans hD
  have hc := (cs hx hl hz hd').trans (mul_le_mul_of_nonneg_right hb (by positivity))
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (by positivity)
  rw [mul_pow]
  refine le_trans (mul_le_mul_of_nonneg_right hc (sq_nonneg _)) ?_
  have h₁ := he.trans (show log x ≤ (log x)^2 by nlinarith)
  field_simp
  linarith [mul_le_mul_of_nonneg_left h₁ (sq_nonneg (x:ℝ))]


lemma adjusted :
    ∀ᶠ x : ℕ in atTop, ∀ z : ℕ, 16 ≤ z → z^53 ≤ x →
      10^8*(cap*(log z)^4) * errsum x (z^26) (z^18) ≤ x := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [wide_error,hg.eventually_ge_atTop (10^8*cap)] with x he hh z hl hs
  have hc := cap_pos
  change 10^8*cap ≤ log x at hh
  have hz := (Nat.le_self_pow (by decide : (53:ℕ)≠0) z).trans hs
  have hl' : (1:ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
  have h₀ : 0 ≤ log z := Real.log_nonneg hl'
  have h₁ : log z ≤ log x := Real.log_le_log (by linarith) (by exact_mod_cast hz)
  have h₂ : 10^8*cap ≤ (log x)^2 := hh.trans (by nlinarith)
  have h₃ : 10^8*(cap*(log z)^4) ≤ (log x)^6 := by
    rw [← mul_assoc,show (6:ℕ)=2+4 by rfl,pow_add]
    exact mul_le_mul h₂ (pow_le_pow_left₀ h₀ h₁ _) (by positivity) (by positivity)
  have hp : 0 ≤ errsum x (z^26) (z^18) := sum_nonneg fun i _ => mul_nonneg (by positivity) (cut_pos _ _ _)
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left h₃ hp).trans (he z (by omega) hs)
def mediumSet (z : ℕ) := (z^18).primesLE \ z.primesLE
lemma mid_info {z l : ℕ} (hl : l∈mediumSet z) :
    Nat.Prime l ∧ z<l ∧ l ≤ z^18 := by
  obtain ⟨h,h'⟩ := mem_sdiff.mp hl
  obtain ⟨h,hp⟩ := Nat.mem_primesLE.mp h
  exact ⟨hp,lt_of_not_ge (fun he => h' (Nat.mem_primesLE.mpr ⟨he,hp⟩)),h⟩

lemma mid_sub {z : ℕ} (_hz : 1 ≤ z) : z.primesLE ⊆ (z^18).primesLE := by
  intro l hl
  obtain ⟨h,hp⟩ := Nat.mem_primesLE.mp hl
  exact Nat.mem_primesLE.mpr ⟨h.trans (Nat.le_self_pow (by decide : (18:ℕ) ≠ 0) z),hp⟩

structure Fits (X : Data) (z : ℕ) : Prop where
  ready : Ready X
  size : 10000 ≤ z
  level : z^26 ≤ X.D
  live : 0 < mass0 X z
  good : sharp X (z^18).primesLE
  control : Precise X z
  error : 10000*remain X (z^18).primesLE 1 ≤ mass0 X z
  pnt : From z
  logLarge : 1000 ≤ log z

lemma onRoot_bound {X : Data} {z l : ℕ} (h : Fits X z) (hl : l∈mediumSet z) :
    onRoot X z l ≤ (51/50*mass0 X z)*rate X l + 4*remain X z.primesLE l := by
  obtain ⟨hp,hz,hu⟩ := mid_info hl
  have hv := h.good.1 l (mem_sdiff.mp hl).1
  have co := Nat.coprime_one_left l
  have he : onRoot X z l =
      ∑ b ∈ X.B l, actual X z.primesLE (1*l) (join 1 l 0 b co) := by
    unfold onRoot stock actual
    rw [← sum_fiberwise_eq_sum_filter _ (X.B l) (fun x => x%l)]
    exact sum_congr rfl fun b hb => by rw [subpool co (hv.2.1 b hb).1]
  have hc (i : ℕ) (hi : i∈z.primesLE) : (1*l).Coprime i := by
    obtain ⟨h,hp'⟩ := Nat.mem_primesLE.mp hi
    rw [one_mul]
    exact (Nat.coprime_primes hp hp').mpr (by omega)
  have hd : 1*l ≤ z^18 := by omega
  have hh (b : ℕ) (hb : b∈X.B l) :
      actual X z.primesLE (1*l) (join 1 l 0 b co) ≤
      (51/50)*base X z.primesLE (1*l)+remain X z.primesLE (1*l) := by
    have hh := h.control (1*l) _ (by omega) (join_prime co (by decide : Nat.Coprime 0 1) (hv.2.1 b hb).2) hc hd
    rw [ite_eq_right (show 1*l≠1 by have := hp.one_lt; omega)] at hh
    have := le_abs_self (dif X z.primesLE (1*l) (join 1 l 0 b co))
    unfold dif at hh this
    linarith
  have hsum := sum_le_sum hh
  rw [he]
  rw [sum_const,nsmul_eq_mul,mul_add] at hsum
  refine hsum.trans (add_le_add ?_ ?_)
  · rw [mul_left_comm,base_mul X co]
    unfold mass0
    exact le_of_eq (by ring)
  rw [one_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hv.2.2.1) (remain_pos X h.ready _ _)

lemma middle_sum {X : Data} {z : ℕ} (h : Fits X z) :
    (∑ l∈mediumSet z, onRoot X z l) ≤ 297/100 * mass0 X z := by
  have hz := h.size
  have hu := medium (a:=z) (k:=18) (mediumSet z) (by omega) h.pnt h.logLarge (by decide)
    (fun _ hi => (mid_info hi).1) (fun _ hi => (mid_info hi).2.1.le) (fun _ hi => (mid_info hi).2.2)
  have hf := sum_le_sum (s:=mediumSet z) fun i hi => h.good.2 i (mem_sdiff.mp hi).1
    (by have := (mid_info hi).2.1; omega)
  rw [← mul_sum] at hf
  unfold c₀ at hu
  have hd : ∑ i∈mediumSet z, rate X i ≤ 291/100 := by linarith [log18]
  have he := rem_sum h.ready z.primesLE (mediumSet z) disjoint_sdiff
  rw [show z.primesLE ∪ mediumSet z = (z^18).primesLE from union_sdiff_of_subset (mid_sub (by omega))] at he
  refine (sum_le_sum (fun i hi => onRoot_bound h hi)).trans ?_
  rw [sum_add_distrib,← mul_sum]
  linarith [h.error,mul_le_mul_of_nonneg_left hd h.live.le,h.live]
lemma square_all {u v D z : ℕ} {B : ℕ → Finset ℕ} (hz : 10000 ≤ z) (hv : z^53 ≤ v)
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
    exact (Nat.pow_le_pow_right (by omega) (by decide : 18+18 ≤ 53)).trans hv
  have hL := Real.log_nonneg (by exact_mod_cast (show 1≤v from le_trans (Nat.one_le_pow _ _ (by omega)) hv) : (1:ℝ) ≤ v)
  have hv' := sum_le_sum (s:=mediumSet z) fun i hi =>
    square_one (u:=u) (D:=D) (z:=z) (Nat.mul_pos (mid_info hi).1.pos (mid_info hi).1.pos)
      (hh i hi) (hc _)
  simp only [Nat.cast_mul,← mul_sum] at hv'
  exact hv'.trans (mul_le_mul_of_nonneg_left ht (by positivity))

def model (u v z : ℕ) (B : ℕ → Finset ℕ) := system u v (z^26) B

lemma loss {v z : ℕ} {X : Data} (hz : 10000 ≤ z) (hm : 0 < mass0 X z)
    (hh : (v:ℝ) ≤ 32*(cap*(log z)^4 * mass0 X z))
    (hsc : 10^10*cap*(log z)^5 ≤ (z:ℝ)) (hv : z^53 ≤ v) (hu : v ≤ z^54) :
    9*v*log v*(1/(z:ℝ)) ≤ mass0 X z/10000 := by
  have hv' : 0 < v := lt_of_lt_of_le (by positivity) hv
  have hl := Real.log_le_log (by positivity : 0<(v:ℝ)) (by exact_mod_cast hu : (v:ℝ) ≤ (z:ℝ)^54)
  rw [Real.log_pow,Nat.cast_ofNat] at hl
  have hL : 0 ≤ log v := Real.log_nonneg (by exact_mod_cast hv')
  have hc : 0 < cap := by linarith [cap_pos]
  have h₀ := mul_le_mul hh hl hL (by positivity)
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith [mul_le_mul_of_nonneg_right hsc hm.le,show 0 ≤ (z:ℝ)*mass0 X z by positivity]

theorem fits :
    ∀ᶠ z : ℕ in atTop, ∀ u v : ℕ, z^53 ≤ u → u < v → v ≤ 32*(v-u) → v ≤ z^54 →
      ∀ B, simple B → Mild (model u v z B) (z^18).primesLE →
        Fits (model u v z B) z ∧
        ∑ l∈mediumSet z, onRoot (model u v z B) z (l*l) ≤ mass0 (model u v z B) z/10000 := by
  obtain ⟨a,ha⟩ := eventually_atTop.mp adjusted
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [precise_eventual,scales,eventually_from,eventually_ge_atTop (10000:ℕ),
    hg.eventually_ge_atTop 1000,eventually_ge_atTop a] with z h₀ hsc hf hz hl h₁ u v hs hv len hu B hc ok
  let X := model u v z B
  let C := cap*(log z)^4
  have sub := mid_sub (show 1 ≤ z by omega)
  have h : Ready X := input hv.le _ _
  have hk : sharp X (z^18).primesLE := ⟨ok.1,fun i hi => rate_prime (ok.1 i hi).1 (hc i)⟩
  have hk' : sharp X z.primesLE := ⟨fun i hi => hk.1 i (sub hi),fun i hi => hk.2 i (sub hi)⟩
  have hm : (v:ℝ)-u ≤ C * mass0 X z := floor_mass h (by omega : 16 ≤ z)
    ⟨hk'.1,fun i hi => ok.2 i (sub hi)⟩
  have hu' : a ≤ u := h₁.trans ((Nat.le_self_pow (by decide : (53:ℕ)≠0) z).trans hs)
  have h₂ := ha u hu' z (by omega) hs
  have h₃ := ha v (hu'.trans hv.le) z (by omega) (hs.trans hv.le)
  have h₄ : 10^8*C*remain X (z^18).primesLE 1 ≤ (v:ℝ)+u := by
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
  have er : 10000*remain X (z^18).primesLE 1 ≤ mass0 X z := by
    apply le_of_mul_le_mul_left _ hpos
    linarith
  refine ⟨⟨h,hz,le_rfl,hm',hk,h₀ X h hk' le_rfl,er,hf,hl⟩,?_⟩
  exact (square_all hz (hs.trans hv.le) (fun d => (hc d).trans (by decide))).trans
    (loss hz hm' (h₅.trans (mul_le_mul_of_nonneg_left hm (by norm_num))) hsc (hs.trans hv.le) hu)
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

lemma mass_lower {X : Data} {z : ℕ} (h : Fits X z) :
    999/1000*mass0 X z ≤ ∑ i∈stock X z, X.f i := by
  have hz := h.size
  have ht := h.control 1 0 (by decide) (by decide) (fun _ _ => Nat.coprime_one_left _)
    (Nat.one_le_pow _ _ (by omega))
  rw [ite_eq_left rfl] at ht
  have hr := remain_mono X h.ready (mid_sub (by omega : 1≤z)) 1
  have ha := neg_le_abs (dif X z.primesLE 1 0)
  have he := h.error
  have hp := h.live
  change _ ≤ actual X z.primesLE 1 0
  unfold dif at ha ht
  unfold mass0 at he hp ⊢
  linarith

lemma tally4 {B : ℕ → Finset ℕ} {u x z : ℕ}
    (hz : 1 ≤ z) (hu : 1 < u) (ht : u < z^54)
    (miss : ∀ l ∈ z.primesLE, x%l ∉ B l)
    (few : (marks B z x id).card ≤ 2)
    (sqfree : ∀ l ∈ mediumSet z, x%(l*l) ∉ B (l*l))
    (detect : ∀ d : ℕ, 1 < d → d ≤ z^36 → d ∣ u → x%d ∈ B d) :
    u.primeFactorsList.length ≤ 4 := by
  let Y := z^18
  let xs := u.primeFactorsList
  let sm := xs.filter (fun v => decide (v ≤ Y))
  let lg := xs.filter (fun v => decide (Y < v))
  have split : sm.length+lg.length = u.primeFactorsList.length := list_partition xs Y
  have hs : Y ≤ z^36 := Nat.pow_le_pow_right hz (by decide : 18 ≤ 36)
  have hband (l : ℕ) (hl : l ∈ sm) : l ∈ mediumSet z := by
    obtain ⟨hl,hle⟩ := List.mem_filter.mp hl
    have hp := Nat.prime_of_mem_primeFactorsList hl
    exact mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨of_decide_eq_true hle,hp⟩,fun h =>
      miss l h (detect l hp.one_lt ((of_decide_eq_true hle).trans hs) (Nat.dvd_of_mem_primeFactorsList hl))⟩
  have nd : sm.Nodup := by
    rw [List.nodup_iff_count_le_one]
    intro l
    by_cases h : l ∈ sm
    · have hp := Nat.prime_of_mem_primeFactorsList (List.mem_filter.mp h).1
      have hh := List.Sublist.count_le l (show sm.Sublist xs from List.filter_sublist)
      unfold xs at hh
      rw [Nat.primeFactorsList_count_eq] at hh
      by_contra! hbig
      have hdiv := (hp.pow_dvd_iff_le_factorization (by omega : u ≠ 0)).mpr
        (show 2 ≤ u.factorization l by omega)
      rw [sq] at hdiv
      have hm := (mid_info (hband l h)).2.2
      have hsq : l*l ≤ z^36 := by
        exact (Nat.mul_le_mul hm hm).trans_eq (by rw [← pow_add])
      have h₁ : 1 < l*l := by nlinarith [hp.two_le]
      exact sqfree l (hband l h) (detect (l*l) h₁ hsq hdiv)
    rw [List.count_eq_zero_of_not_mem h]; decide
  have sub : sm.toFinset ⊆ marks B z x id := by
    intro l h
    have hl := List.mem_toFinset.mp h
    have hi := (List.mem_filter.mp hl).1
    exact mem_filter.mpr ⟨hband l hl,detect l (Nat.prime_of_mem_primeFactorsList hi).one_lt
      ((mid_info (hband l hl)).2.2.trans hs) (Nat.dvd_of_mem_primeFactorsList hi)⟩
  have hc : sm.length ≤ 2 := by
    rw [← List.toFinset_card_of_nodup nd]
    exact (card_le_card sub).trans few
  have big (ys : List ℕ) (hy : ∀ l ∈ ys, Y ≤ l) : Y^ys.length ≤ ys.prod := by
    induction ys with
    | nil => simp
    | cons l ys ih =>
      rw [List.length_cons,List.prod_cons,pow_succ']
      exact Nat.mul_le_mul (hy l (by simp)) (ih (fun i hi => hy i (by simp [hi])))
  have hprod : Y^lg.length ≤ u := by
    refine le_trans (big _ (fun i hi => le_of_lt (of_decide_eq_true (List.mem_filter.mp hi).2))) ?_
    have h := (show lg.Sublist xs from List.filter_sublist).prod_dvd_prod
    unfold xs at h
    rw [Nat.prod_primeFactorsList (by omega)] at h
    exact Nat.le_of_dvd (by omega) h
  have hl : lg.length < 3 := by
    by_contra! hh
    have h := (Nat.pow_le_pow_right (by unfold Y; positivity : 0 < Y) hh).trans hprod
    unfold Y at h
    rw [← pow_mul] at h
    exact (not_le_of_gt ht) h
  omega






#print axioms fits
#print axioms middle_sum
#print axioms mass_lower
#print axioms tally4
end
end Barycenter.BV.Dynamic
