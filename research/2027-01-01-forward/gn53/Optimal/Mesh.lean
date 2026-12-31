import Bins
open Finset Real Filter GN53.Packets GN53.Packets.Slice GN53.ChenMean
open scoped Classical
noncomputable section
namespace GN53.ChenGrid
set_option maxHeartbeats 2200000

def cell (i j : ℕ) : ℝ := 24576*w i / ((s i-j:ℕ):ℝ)
def lineWeight (i j p b x : ℕ) : ℝ :=
  if x = p*b then cell i j*(1/p)*(1/(b:ℝ)) else 0

lemma positive (i j p b x : ℕ) : 0 ≤ lineWeight i j p b x := by
  unfold lineWeight cell
  split <;> positivity

lemma expand {k n : ℕ} (hk : 2200 ≤ k) (hn : 2^k ≤ n) (hu : n < 2*2^k)
    (hl : 2 ≤ stepLog n) (x : ℕ) :
    16*coeff k n (log n) x/x ≤ ∑ i ∈ Ico 3072 8192, ∑ j ∈ Ico (a i) (r i+1),
      ∑ p ∈ primes n i, ∑ b ∈ primes n j, lineWeight i j p b x := by
  by_cases hx : coeff k n (log n) x = 0
  · rw [hx,mul_zero,zero_div]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      sum_nonneg fun _ _ => positive _ _ _ _ _
  obtain ⟨i,hi,j,hj,p,hp,b,hb,he,hw⟩ := point hk hn hu hl hx
  refine le_trans ?_ (single_le_sum (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => positive _ _ _ _ _) hi)
  refine le_trans ?_ (single_le_sum (fun _ _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => positive _ _ _ _ _) hj)
  refine le_trans ?_ (single_le_sum (fun _ _ => sum_nonneg fun _ _ => positive _ _ _ _ _) hp)
  refine le_trans ?_ (single_le_sum (fun _ _ => positive _ _ _ _ _) hb)
  rw [lineWeight,ite_eq_left he]
  exact hw

lemma aggregate {k n : ℕ} (hk : 2200 ≤ k) (hn : 2^k ≤ n) (hu : n < 2*2^k)
    (hl : 2 ≤ stepLog n) :
    raw k n ≤ ∑ i ∈ Ico 3072 8192, ∑ j ∈ Ico (a i) (r i+1),
      cell i j * (∑ p ∈ primes n i,1/(p:ℝ)) * (∑ b ∈ primes n j,1/(b:ℝ)) := by
  let S := Ioc (cut k) (top k n/cut k)
  refine (sum_le_sum (s:=S) (fun x _ => expand hk hn hu hl x)).trans ?_
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  rw [sum_comm]
  apply sum_le_sum
  intro j _
  rw [sum_comm,mul_assoc,sum_mul,mul_sum]
  apply sum_le_sum
  intro p _
  rw [sum_comm,←mul_assoc,mul_sum]
  apply sum_le_sum
  intro b _
  by_cases h : p*b ∈ S
  · rw [sum_eq_single_of_mem (p*b) h (by intro y _ hy; simp [lineWeight,hy])]
    simp [lineWeight]
  rw [sum_eq_zero (by
    intro y hy
    have he : y ≠ p*b := fun eq => h (eq ▸ hy)
    simp [lineWeight,he])]
  unfold cell
  positivity

theorem raw_bound :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, 2^k ≤ n → n < 2*2^k →
      raw k n ≤ 65561/100000 := by
  obtain ⟨b,hb⟩ := eventually_atTop.1 density
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop b,eventually_ge_atTop (2200:ℕ),
    hg.eventually_ge_atTop 49152] with k h hk hl n hn hu
  have hkn := (Nat.lt_two_pow_self (n:=k)).le.trans hn
  have hlog : 49152 ≤ log n := le_trans hl (log_le_log
    (by exact_mod_cast (by omega : 0 < k)) (Nat.cast_le.mpr hkn))
  have hd := hb n (h.trans hkn)
  refine (aggregate hk hn hu (by unfold stepLog;linarith)).trans ?_
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left grid_upper
    (by norm_num : 0 ≤ (100001/100000:ℝ)^2)).trans (by norm_num))
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  rw [mul_sum]
  apply sum_le_sum
  intro j hj
  obtain ⟨hi',hj',_⟩ := inside hi hj
  have hc : 0 ≤ cell i j := by unfold cell; positivity
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (hd i hi') hc) (hd j hj')
    (sum_nonneg fun _ _ => by positivity) (by positivity)).trans_eq ?_
  unfold cell cost
  ring

theorem total_bound :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, 2^k ≤ n → n < 2*2^k →
      (Ydata k n).mass ≤ 65568/100000*len k := by
  filter_upwards [mass_upper,raw_bound] with k ha hb n hn hu
  refine (ha n hn hu).trans ((mul_le_mul_of_nonneg_left (hb n hn hu) (by positivity)).trans ?_)
  linarith only [Nat.cast_nonneg (α:=ℝ) (len k)]

#print axioms aggregate
#print axioms raw_bound
#print axioms total_bound
end GN53.ChenGrid


