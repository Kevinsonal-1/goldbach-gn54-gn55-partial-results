import Theta11
import Join11
namespace GN53.Packets.Slice.Front
open Real Finset Filter Barycenter.BV GN53.ThetaNet
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000

def interval (z t : ℕ) := t.primesLE \ z.primesLE

lemma omitted {n z t : ℕ} (hz : 1000000 ≤ z) (hn : 0<n) (h : n ≤ (z+1)^8) :
    (∑ i∈interval z t, if i ∣ n then 1/(i:ℝ) else 0) ≤ 8/1000000 := by
  let P := (interval z t).filter fun i => i ∣ n
  have hi (i : ℕ) (hh : i∈P) : z < i ∧ i ∈ n.primeFactors := by
    obtain ⟨hm,hd⟩ := mem_filter.mp hh
    obtain ⟨ht,he⟩ := mem_sdiff.mp hm
    have hp := (Nat.mem_primesLE.mp ht).2
    exact ⟨lt_of_not_ge fun h => he (Nat.mem_primesLE.mpr ⟨h,hp⟩),
      Nat.mem_primeFactors.mpr ⟨hp,hd,hn.ne'⟩⟩
  have hp : (z+1)^P.card ≤ ∏ i∈P,i := by
    rw [←prod_const]
    exact prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun i h => (hi i h).1)
  have hd : (∏ i∈P,i) ∣ n :=
    (prod_dvd_prod_of_subset P n.primeFactors (fun i => i) (fun i h => (hi i h).2)).trans
      (Nat.prod_primeFactors_dvd n)
  have hc : P.card ≤ 8 := by
    by_contra! hh
    exact (Nat.pow_lt_pow_right (by omega : 1 < z+1) hh).not_ge
      ((hp.trans (Nat.le_of_dvd hn hd)).trans h)
  rw [←sum_filter]
  have hh : ∀ i∈P, 1/(i:ℝ) ≤ 1/1000000 := by
    intro i h
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hz.trans (hi i h).1.le)
  refine (sum_le_sum hh).trans ?_
  rw [sum_const,nsmul_eq_mul]
  linarith [show (P.card:ℝ)≤8 by exact_mod_cast hc]

lemma sum_floor {k n z t : ℕ} (hz : 1000000 ≤ z) (hn : 0<n)
    (h : n ≤ (z+1)^8) (hg : ∀ i≥z, Good i) (ht : z ≤ t)
    (hL : 1000000 ≤ log z) :
    99998/100000*(log (log t)-log (log z)) ≤
      (∑ i∈interval z t, rate (X k n) i)+10/1000000 := by
  have hl (i : ℕ) (hi : i ∈ interval z t) :
      1/(i:ℝ) ≤ rate (X k n) i + if i ∣ n then 1/(i:ℝ) else 0 := by
    have hp := (Nat.mem_primesLE.mp (mem_sdiff.mp hi).1).2
    have ht : 0 < (i.totient:ℝ) := by exact_mod_cast (Nat.totient_pos.mpr hp.pos)
    split
    · exact le_add_of_nonneg_left (by unfold rate;positivity)
    rename_i hd
    have he : n%i ∈ (X k n).B i := mem_erase.mpr
      ⟨fun h => hd (Nat.dvd_of_mod_eq_zero h),mem_insert_self _ _⟩
    have hc : (1:ℝ) ≤ ((X k n).B i).card := by exact_mod_cast card_pos.mpr ⟨_,he⟩
    rw [add_zero,rate]
    exact div_le_div₀ (by positivity) hc ht (by exact_mod_cast Nat.totient_le i)
  have hs := sum_le_sum hl
  rw [sum_add_distrib] at hs
  have hh := GN53.ThetaNet.lower (by omega : 100000 ≤ z) ht hL hg
  have ho := omitted (t:=t) hz hn h
  unfold interval at *
  linarith only [hs,hh,ho]

lemma log_ratio {n z t : ℕ} (hz : 1000000 ≤ z) (ht : z≤t)
    (hL : 1000000 ≤ log z) (hs : z^8<n) (hu : n≤(t+1)^6) :
    -(log (7501/10000)) + 10/1000000 ≤
      99998/100000*(log (log t)-log (log z)) := by
  have h₀ : 0 < (z:ℝ) := by exact_mod_cast (show 0<z by omega)
  have h₁ : 0 < (t:ℝ) := by exact_mod_cast (show 0<t by omega)
  have h₂ := hL.trans (log_le_log h₀ (by exact_mod_cast ht : (z:ℝ)≤t))
  have hp := log_le_log (by positivity : 0 < (z:ℝ)^8)
    (by exact_mod_cast hs.le.trans hu : (z:ℝ)^8 ≤ ((t:ℝ)+1)^6)
  rw [log_pow,log_pow] at hp
  push_cast at hp
  have he := log_le_sub_one_of_pos (by positivity : 0 < ((t:ℝ)+1)/t)
  rw [log_div (by positivity) h₁.ne'] at he
  have ht' : (1000000:ℝ) ≤ t := by exact_mod_cast hz.trans ht
  have hsmall : ((t:ℝ)+1)/t ≤ 2 := (div_le_iff₀ h₁).mpr (by linarith)
  have h₃ : (4/3:ℝ)*log z ≤ log t + 1 := by linarith
  have h₄ := log_le_log (by have : 0<log z := (by linarith);positivity :
    0<(4/3:ℝ)*log z) h₃
  rw [log_mul (by norm_num) (by linarith)] at h₄
  have h₅ := log_le_sub_one_of_pos (by have : 0<log t := (by linarith);positivity :
    0<(log t+1)/log t)
  rw [log_div (by linarith) (by linarith)] at h₅
  have h₆ : (log t+1)/log t ≤ 1+1/1000000 :=
    (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hs' := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1/(7501/10000*(4/3)))
  rw [log_div (by norm_num) (by norm_num),log_one,log_mul (by norm_num) (by norm_num)] at hs'
  linarith only [h₄,h₅,h₆,hs',log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4/3)]

#print axioms omitted
#print axioms sum_floor
#print axioms log_ratio
end
end GN53.Packets.Slice.Front
