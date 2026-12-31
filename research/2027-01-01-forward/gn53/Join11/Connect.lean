import Basket
import OrigBV11
import Size11
open Finset Real Filter GN53.Packets GN53.Packets.Slice Barycenter.BV
open GN53.Packets.Slice.Front
open Barycenter.BV.Dynamic.Cut (Range)
open scoped Classical
noncomputable section
namespace GN53.ChenMean
set_option maxHeartbeats 2000000

lemma admissible :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, 2^k ≤ n → n < 2*2^k →
    (log n)^55*level k ≤ √((n/2:ℕ):ℝ) := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨b,hb⟩ := eventually_atTop.1 (Barycenter.BV.Dynamic.Front.width ((56:ℕ):ℝ))
  filter_upwards [eventually_ge_atTop (10000000000:ℕ),eventually_ge_atTop b,
    hg.eventually_ge_atTop 2] with k hk h₀ h₂ n hn hu
  have hkn := (Nat.lt_two_pow_self (n:=k)).le.trans hn
  have hl : 2 ≤ log n := le_trans h₂ (log_le_log
    (by exact_mod_cast (by omega : 0 < k)) (Nat.cast_le.mpr hkn))
  have hl' := (logs hk hn hu).2.2.2.2
  obtain ⟨h₁,h₃,_⟩ := size_nat hk hn hu
  have hl'' := log_le_log (by exact_mod_cast (by omega : 0 < 4*len k))
    (Nat.cast_le.mpr (by omega : 4*len k ≤ n))
  have hp := hb n (h₀.trans hkn) (level k) (by unfold GN53.Packets.Slice.Front.level; positivity) (by linarith)
  rw [Real.rpow_natCast,←Real.sqrt_eq_rpow,le_div_iff₀ (by positivity)] at hp
  have hq : √(n:ℝ) ≤ 2*√((n/2:ℕ):ℝ) := by
    rw [←sqrt_sq (by norm_num : (0:ℝ)≤2),←sqrt_mul (by positivity)]
    apply sqrt_le_sqrt
    norm_num
    exact_mod_cast (by omega : n ≤ 4*(n/2))
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ)<2)
  have ht := mul_le_mul_of_nonneg_right hl (by positivity : 0≤(log n)^55*(level k))
  linarith only [hp,hq,ht]

def Ydata (k n : ℕ) := chenData k n (level k) (log n)

lemma relative {k n : ℕ} (hk : 10000000000 ≤ k) (hn : 2^k ≤ n) (hu : n < 2*2^k)
    {M E : ℝ} (he : E*(log n)^6 ≤ 16*n) (hm : (len k:ℝ)*log n ≤ 128*((k:ℝ)+1)^2*M) :
    10000*E ≤ M := by
  have hx : (10000000000:ℝ) ≤ k := by exact_mod_cast hk
  have hp : (k:ℝ)+1 ≤ 3*log n := by
    have hh := log_le_log (by positivity : (0:ℝ)<2^k) (by exact_mod_cast hn : (2:ℝ)^k ≤ n)
    rw [log_pow] at hh
    nlinarith [Real.log_two_gt_d9]
  have hl : 1000 ≤ log n := by linarith
  have hl' : 0 < log n := by linarith
  have hm' : 0 ≤ M := nonneg_of_mul_nonneg_right
    ((show 0 ≤ (len k:ℝ)*log n by positivity).trans hm) (by positivity)
  have h₁ : (n:ℝ) ≤ 128*((k:ℝ)+1)*len k := by exact_mod_cast (size_nat hk hn hu).2.2
  have h₂ := (mul_le_mul_of_nonneg_right h₁ hl'.le).trans_eq
    (show 128*((k:ℝ)+1)*len k*log n = 128*((k:ℝ)+1)*(len k*log n) by ring)
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_left hm (by positivity))
  have h₄ : (n:ℝ) ≤ 128*128*27*(log n)^2*M := by
    apply le_of_mul_le_mul_right _ hl'
    have h₅ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hp 3) hm'
    linarith only [h₃,h₅]
  have h₆ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hl 4)
    (by positivity : 0 ≤ (log n)^2*M)
  apply le_of_mul_le_mul_right _ (show 0 < (log n)^6 by positivity)
  linarith only [he,h₄,h₆,show 0 ≤ (log n)^2*M by positivity]

theorem switched_inputs :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, 2^k ≤ n → n < 2*2^k → Even n →
    ∀ t : ℕ, t^4 < n → ∀ c : ℝ, 6*log c = log n →
    ∀ w : ℕ, 10000 ≤ w → Barycenter.BV.From w → 1000 ≤ log w →
    w ≤ t → (t:ℝ) ≤ c → log ((w^w:ℕ):ℝ)+4 ≤ (1/1000)*log c →
    ∀ M : ℝ, (len k:ℝ)*log n ≤ 128*((k:ℝ)+1)^2*M →
    Range (Ydata k n) t w c ∧ 2999/1000*log c ≤ log (Ydata k n).D ∧
    10000*remain (Ydata k n) t.primesLE 1 ≤ M ∧
    log n*((switched k n True).card + 2*((switched k n False).card:ℝ)) ≤
      ∑ m ∈ stock (Ydata k n) t, (Ydata k n).f m := by
  filter_upwards [admissible,input,eventually_ge_atTop (10000000000:ℕ)] with k hq h hk
    n hn hu he t ht c hc w hw hf hl ht' htc hr M hm
  have hd : 0 < level k := by unfold GN53.Packets.Slice.Front.level; positivity
  have hL := logs hk hn hu
  have htn := (Nat.le_self_pow (by decide : (4:ℕ) ≠ 0) t).trans ht.le
  obtain ⟨h₁,h₂⟩ := h n hn hu (level k) hd (hq n hn hu) (log n) hL.1.le le_rfl t htn
  refine ⟨⟨h₁,hd,hw,hf,hl,ht',htc,good he k _,hr⟩,?_,relative hk hn hu h₂ hm,
    second (by omega) hn hu ht hL.1.le le_rfl _⟩
  change 2999/1000*log c ≤ log (level k)
  linarith only [hc,hL.1,hL.2.2.2.1]

theorem assembled :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, 2^k ≤ n → n < 2*2^k → Even n →
    ∀ t : ℕ, t^6 < n →
    (Ydata k n).D = level k ∧ Ready (Ydata k n) ∧ sharp (Ydata k n) t.primesLE ∧
    remain (Ydata k n) t.primesLE 1 * (log n)^6 ≤ 16*n ∧
    log n*((switched k n True).card + 2*((switched k n False).card:ℝ)) ≤
      ∑ m ∈ stock (Ydata k n) t, (Ydata k n).f m := by
  filter_upwards [admissible,input,eventually_ge_atTop (10000000000:ℕ)] with k hq h hk
    n hn hu he t ht
  have hd : 0 < level k := by unfold GN53.Packets.Slice.Front.level; positivity
  have hL := (logs hk hn hu).1.le
  have htn := (Nat.le_self_pow (by decide : (6:ℕ) ≠ 0) t).trans ht.le
  have ht' : t^4 < n := by
    by_cases ht₀ : t = 0
    · simpa [ht₀] using ht
    exact (Nat.pow_le_pow_right (by omega : 0 < t) (by decide : 4 ≤ 6)).trans_lt ht
  obtain ⟨h₁,h₂⟩ := h n hn hu (level k) hd (hq n hn hu) (log n) hL le_rfl t htn
  exact ⟨rfl,h₁,good he k _,h₂,second (by omega) hn hu ht' hL le_rfl _⟩

#print axioms assembled
#print axioms admissible
#print axioms relative
#print axioms switched_inputs
end GN53.ChenMean

