import End12
import Apply
namespace GN53.Sweep
open Real Finset Filter GN53.Packets GN53.Packets.Slice.Front
open GN53.ChenGrid
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
variable {k n : ℕ}

lemma bill_small (hk : 30000≤k) (hu : n<2*2^k) :
    128000*((k:ℝ)+1)^2*((Arc.ceiling k:ℝ)+4*√(n:ℝ)) < len k := by
  have h₁ : 100*k≤ mult k := by
    unfold mult
    have := growth (a:=9*k/20) (by omega)
    omega
  have h₂ : n ≤ (3^(k/3-2))^2 := by
    calc
      n ≤ 2^(k+1) := by rw [pow_succ'];omega
      _ ≤ 2^(19*(k/18-1)) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ 3^(12*(k/18-1)) := by
        rw [pow_mul,pow_mul]
        exact Nat.pow_le_pow_left (by decide : 2^19 ≤ 3^12) _
      _ ≤ (3^(k/3-2))^2 := by rw [←pow_mul];exact Nat.pow_le_pow_right (by decide) (by omega)
  have h₃ : √(n:ℝ) ≤ (3:ℝ)^(k/3-2) :=
    (Real.sqrt_le_iff).mpr ⟨by positivity,by exact_mod_cast h₂⟩
  have h₄ : Arc.ceiling k+4*3^(k/3-2) ≤ mult k*(2*k*limit k) := by
    unfold Arc.ceiling limit
    have hh : 4≤6*k^3 := by
      have : 1 ≤ k^3 := Nat.one_le_pow _ _ (by omega)
      omega
    linarith only [Nat.mul_le_mul_right (2*k*(k*3^(k/3-2))) h₁,
      Nat.mul_le_mul_right (3^(k/3-2)) hh]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₃ (by norm_num))) (by positivity)) ?_
  exact_mod_cast (Nat.mul_le_mul_left _ h₄).trans_lt (large_room hk)

lemma tiny {M : ℝ} (hk : 10000000000≤k) (hn : 2^k≤n) (hu : n<2*2^k)
    (hmain : (len k:ℝ)*log n ≤ 128*((k:ℝ)+1)^2*M)
    (hf : ¬target k n) :
    1000*Arc.convolution k n < M*log n := by
  have hlog := (logs hk hn hu).1
  have h₀ := bill_small (by omega : 30000≤k) hu
  have h₁ : 1000*((Arc.ceiling k:ℝ)+4*√(n:ℝ))*log n < M := by
    apply lt_of_mul_lt_mul_left _ (show 0≤128*((k:ℝ)+1)^2 by positivity)
    linarith only [mul_lt_mul_of_pos_right h₀ hlog,hmain]
  have h₂ := Arc.deficit (by omega : 186≤k) hn hf
  unfold Arc.bill at h₂
  linarith only [h₂,mul_lt_mul_of_pos_right h₁ hlog]

#print axioms bill_small
#print axioms tiny
end
end GN53.Sweep
