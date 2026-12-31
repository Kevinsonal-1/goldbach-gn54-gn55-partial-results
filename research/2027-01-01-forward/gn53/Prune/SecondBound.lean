import TwinTwo

namespace GN53.Slots.Second
open Filter
open scoped Topology
noncomputable section

def legal (k n : ℕ) : Prop := 2^k ≤ n ∧ n < 2*2^k ∧ Even n
def loss (k n : ℕ) : ℝ := (k:ℝ)*Real.logb 3 2 - twoMax k n
def normalized (n : ℕ → ℕ) (k : ℕ) : ℝ := loss k (n k) / Real.logb 3 k
def gain (k : ℕ) := Nat.log 3 (height k^2/6000)

theorem gain_atTop : Tendsto gain atTop atTop := by
  refine tendsto_atTop.2 fun u => ?_
  filter_upwards [high_enough (3^u*6000)] with k hk
  exact Nat.le_log_of_pow_le (by decide)
    ((Nat.le_div_iff_mul_le (by decide : 0 < 6000)).mpr
      (hk.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)))

theorem bounds : ∀ᶠ k in atTop, ∀ n, legal k n →
    Real.logb 3 k - Real.logb 3 2 ≤ loss k n ∧
    loss k n + gain k ≤ 4*Real.logb 3 k + 14 := by
  filter_upwards [double_two,pointwise_optimal_two,eventually_ge_atTop (2200:ℕ)]
    with k h2 hp hk n h
  obtain ⟨hl,hu,he⟩ := h
  have hm : slots k + gain k ≤ twoMax k n := (h2 n hl hu he).2.1
  have hx := (hp n hl hu he).2.2.2.2
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hr : (k:ℝ) * 3^twoMax k n ≤ 2*2^k := by exact_mod_cast hx.trans hu.le
  have ht := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 3) (by positivity) hr
  rw [Real.logb_mul hk0.ne' (by positivity),Real.logb_mul (by norm_num) (by positivity),
    Real.logb_pow,Real.logb_pow,Real.logb_self_eq_one (by norm_num)] at ht
  have hn' := Nat.lt_floor_add_one (Real.logb (3:ℕ) ((2^k:ℕ):ℝ))
  rw [Real.natFloor_logb_natCast] at hn'
  push_cast at hn'
  rw [Real.logb_pow] at hn'
  have hb := Real.natLog_le_logb k 3
  push_cast at hb
  have hfour : (Nat.log 3 (2^k):ℝ) + gain k ≤ twoMax k n + 4*(Nat.log 3 k:ℝ) + 13 := by
    exact_mod_cast (show Nat.log 3 (2^k) + gain k ≤ twoMax k n + 4*Nat.log 3 k + 13 by
      have := loss_four hk
      omega)
  unfold loss
  exact ⟨by linarith only [ht],by linarith only [hn',hb,hfour]⟩

theorem unbounded_gain {n : ℕ → ℕ} (h : ∀ᶠ k in atTop, legal k (n k)) :
    Tendsto (fun k : ℕ => 4*Real.logb 3 k - loss k (n k)) atTop atTop := by
  refine tendsto_atTop.2 fun x => ?_
  have hx : Tendsto (fun k => (gain k:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp gain_atTop
  filter_upwards [h,bounds,hx.eventually (eventually_ge_atTop (x+14))] with k hh hb hg
  change x+14 ≤ (gain k:ℝ) at hg
  linarith only [hg,(hb _ hh).2]

theorem limits {n : ℕ → ℕ} (h : ∀ᶠ k in atTop, legal k (n k)) :
    1 ≤ liminf (normalized n) atTop ∧
    liminf (normalized n) atTop ≤ limsup (normalized n) atTop ∧
    limsup (normalized n) atTop ≤ 4 := by
  have ht : Tendsto (fun k : ℕ => Real.logb 3 k) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1:ℝ) < 3)).comp tendsto_natCast_atTop_atTop
  have ha : Tendsto (fun k : ℕ => 1 - Real.logb 3 2 / Real.logb 3 k) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub
      ((tendsto_const_nhds (x:=Real.logb 3 2)).div_atTop ht)
  have hb : Tendsto (fun k : ℕ => 4 + 14 / Real.logb 3 k) atTop (𝓝 4) := by
    simpa using (tendsto_const_nhds (x:=(4:ℝ))).add
      ((tendsto_const_nhds (x:=(14:ℝ))).div_atTop ht)
  have hh : ∀ᶠ k : ℕ in atTop,
      1 - Real.logb 3 2 / Real.logb 3 k ≤ normalized n k ∧
      normalized n k ≤ 4 + 14 / Real.logb 3 k := by
    filter_upwards [h,bounds,ht.eventually (eventually_gt_atTop 0)] with k hn h' hk
    have hk' : 0 < Real.logb 3 k := hk
    obtain ⟨hl,hu⟩ := h' _ hn
    unfold normalized
    constructor
    · field_simp
      linarith
    · field_simp
      linarith [Nat.cast_nonneg (α:=ℝ) (gain k)]
  have hlo : IsBoundedUnder (· ≥ ·) atTop (normalized n) :=
    ⟨0, (hh.and (ha.eventually (le_mem_nhds (by norm_num : (0:ℝ)<1)))).mono
      fun _ h' => le_trans h'.2 h'.1.1⟩
  have hhi : IsBoundedUnder (· ≤ ·) atTop (normalized n) :=
    ⟨5, (hh.and (hb.eventually (ge_mem_nhds (by norm_num : (4:ℝ)<5)))).mono
      fun _ h' => le_trans h'.1.2 h'.2⟩
  refine ⟨?_,liminf_le_limsup hhi hlo,?_⟩
  · rw [← ha.liminf_eq]
    exact liminf_le_liminf (hh.mono fun _ h' => h'.1)
      ha.isBoundedUnder_ge hhi.isCoboundedUnder_ge
  · rw [← hb.limsup_eq]
    exact limsup_le_limsup (hh.mono fun _ h' => h'.2)
      hlo.isCoboundedUnder_le hb.isBoundedUnder_le

#print axioms bounds
#print axioms unbounded_gain
#print axioms limits
end
end GN53.Slots.Second

