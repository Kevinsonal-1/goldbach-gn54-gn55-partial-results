import Mathlib
namespace GN53.ThetaNet
open Finset Real Filter
noncomputable section
set_option maxHeartbeats 1800000

def harmonic (i : ℕ) := ∑ p∈i.primesLE, 1/(p:ℝ)
def potential (i : ℕ) := harmonic i - Chebyshev.theta i/((i:ℝ)*log i)
def Good (i : ℕ) := 99999/100000*(i:ℝ) ≤ Chebyshev.theta i ∧ Chebyshev.theta i ≤ 2*i

lemma eventually_good : ∀ᶠ i : ℕ in atTop, Good i := by
  have hc := tendsto_natCast_atTop_atTop (R:=ℝ)
  have h := Chebyshev.tendsto_theta_div_atTop.comp hc
  filter_upwards [h.eventually (lt_mem_nhds (by norm_num : (99999:ℝ)/100000 < 1)),
    h.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 2)),eventually_ge_atTop (1:ℕ)]
    with i h₁ h₂ hi
  have hi' : (0:ℝ) < i := by exact_mod_cast hi
  exact ⟨((lt_div_iff₀ hi').mp h₁).le,((div_lt_iff₀ hi').mp h₂).le⟩

lemma telescoping {i : ℕ} (hi : 1 < i) :
    potential (i+1)-potential i =
    Chebyshev.theta i/((i:ℝ)*log i)-Chebyshev.theta i/((↑(i+1:ℕ):ℝ)*log (i+1:ℕ)) := by
  have h₀ : i+1∉i.primesLE := fun h => (Nat.not_succ_le_self i) (Nat.mem_primesLE.mp h).1
  have h₁ : 0 < (↑(i+1:ℕ):ℝ) := by positivity
  have h₂ := log_pos (by exact_mod_cast (show 1 < i+1 by omega) : (1:ℝ)<(↑(i+1:ℕ):ℝ))
  unfold potential harmonic
  rw [Chebyshev.theta_eq_sum_primesLE_log,Chebyshev.theta_eq_sum_primesLE_log,Nat.primesLE_succ]
  split
  · rw [sum_insert h₀,sum_insert h₀,add_div]
    have he : log (i+1:ℕ)/((↑(i+1:ℕ):ℝ)*log (i+1:ℕ)) = 1/(↑(i+1:ℕ):ℝ) := by
      field_simp
    rw [he]
    ring
  ring

lemma gap {x y : ℝ} (hx : 100000 ≤ x) (hy : y=x+1) :
    99998/100000*(log (log y)-log (log x)) ≤
      (99999/100000*x)*(1/(x*log x)-1/(y*log y)) := by
  have h₀ : 0<x := by linarith
  have h₁ : 0<y := by linarith
  have hl := log_pos (by linarith : 1<x)
  have hr := log_pos (by linarith : 1<y)
  have hh := log_le_log h₀ (by linarith : x≤y)
  have ht := log_le_sub_one_of_pos (div_pos hr hl)
  rw [log_div hr.ne' hl.ne'] at ht
  have hs := log_le_sub_one_of_pos (div_pos h₁ h₀)
  rw [log_div h₁.ne' h₀.ne',le_sub_iff_add_le,le_div_iff₀ h₀] at hs
  have hd : log (log y)-log (log x) ≤ 1/(x*log x) := by
    refine ht.trans ?_
    rw [sub_le_iff_le_add]
    field_simp
    linarith
  have hb := one_div_le_one_div_of_le (mul_pos h₁ hl) (mul_le_mul_of_nonneg_left hh h₁.le)
  refine (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ)≤99998/100000)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sub_le_sub_left hb _) (by positivity))
  rw [hy]
  field_simp
  nlinarith

lemma increase {i : ℕ} (hi : 100000 ≤ i) (hg : Good i) :
    99998/100000*(log (log (i+1:ℕ))-log (log i)) ≤ potential (i+1) - potential i := by
  have hx : (100000:ℝ) ≤ i := by exact_mod_cast hi
  have hu : (i:ℝ) ≤ ↑(i+1:ℕ) := by push_cast;linarith
  have hl := log_pos (by linarith : (1:ℝ) < i)
  have hp : 0 < (i:ℝ) := by linarith
  rw [telescoping (by omega : 1 < i),div_eq_mul_one_div (Chebyshev.theta i),
    div_eq_mul_one_div (Chebyshev.theta i),←mul_sub]
  refine (gap hx (by push_cast;rfl : (↑(i+1:ℕ):ℝ)=i+1)).trans (mul_le_mul_of_nonneg_right hg.1 ?_)
  exact sub_nonneg.mpr (one_div_le_one_div_of_le (mul_pos hp hl)
    (mul_le_mul hu (log_le_log hp hu) hl.le (hp.le.trans hu)))

theorem lower {z t : ℕ} (hz : 100000 ≤ z) (ht : z ≤ t) (hL : 1000000 ≤ log z)
    (hg : ∀ i≥z, Good i) :
    99998/100000*(log (log t)-log (log z)) ≤
      (∑ l∈t.primesLE \ z.primesLE, 1/(l:ℝ)) + 2/1000000 := by
  have hm : 99998/100000*(log (log t)-log (log z)) ≤ potential t-potential z := by
    induction t,ht using Nat.le_induction with
    | base => simp
    | succ i hi ih => linarith only [ih,increase (hz.trans hi) (hg i hi)]
  have hv : z.primesLE ⊆ t.primesLE := by
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans ht,(Nat.mem_primesLE.mp hp).2⟩
  have hs : (∑ l∈t.primesLE \ z.primesLE, 1/(l:ℝ))+harmonic z = harmonic t :=
    sum_sdiff hv
  have hp : 0 < (z:ℝ) := by exact_mod_cast (show 0<z by omega)
  have hl : 0 < log z := by linarith
  have h₁ : Chebyshev.theta z / ((z:ℝ)*log z) ≤ 2/1000000 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [(hg z le_rfl).2,mul_le_mul_of_nonneg_left hL hp.le]
  have ht' := log_pos (by exact_mod_cast (show 1<t by omega) : (1:ℝ)<t)
  have h₂ : 0 ≤ Chebyshev.theta t / ((t:ℝ)*log t) :=
    div_nonneg (le_trans (by positivity) (hg t ht).1) (by positivity)
  unfold potential at hm
  linarith only [hm,hs,h₁,h₂]

#print axioms lower
end
end GN53.ThetaNet
