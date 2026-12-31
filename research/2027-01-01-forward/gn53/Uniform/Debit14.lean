import Roots14
import Sum14
namespace GN53.Narrow
open Real Finset Filter GN53.Packets GN53.Packets.Chen GN53.Packets.Slice GN53.Packets.Slice.Front GN53.ChenGrid
open Barycenter.BV
open Barycenter.BV.Dynamic.Cut (depth)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
variable {k n z a b i : ℕ}


variable {t w : ℕ} {Y : Data} {v c : ℝ}

def tax (k n b : ℕ) := ((hits k n b).card:ℝ)*log b

lemma unit_tax (hk : 10000000000≤k) (hn : 2^k≤n) (hu : n<2*2^k)
    (cut : ∀ l : ℕ,l≤z ↔ l^8<n)
    (h : Inputs k n (X k n) Y z t w (sized n 8) v c (log n) (GN53.Packets.Slice.marked n))
    (hb : b∈smallB n) :
    tax k n b ≤ main k n z*cost k n b + 4*remain (X k n) z.primesLE b := by
  obtain ⟨hl,_,hh,_⟩ := logs hk hn hu
  obtain ⟨hd,htop,_⟩ := size_nat hk hn hu
  obtain ⟨hw,hw'⟩ := weight_range hl hb
  have hm := (mem_filter.mp hb).1
  have hr := single_bound (H:=level k) hd htop hm cut
  have h₀ := Barycenter.BV.Dynamic.Cut.marked h.startX h.ha h.xlevel h.size
    (h.ht b hm) (h.lo b hm) (h.hi b hm) (h.valid b hm)
  have hp : 0≤log (4*len k:ℕ) := log_nonneg (by exact_mod_cast (show 1≤4*len k by omega))
  have h₁ : log n ≤ 10001/10000*log (4*len k:ℕ) := by linarith
  have h₂ := mul_le_mul_of_nonneg_left h₁ hw
  have h₃ : weight n b*log n=10001/10000*log b := by
    unfold weight;rw [mul_assoc,div_mul_cancel₀ _ hl.ne']
  have h₄ : log b ≤ weight n b*log (4*len k:ℕ) := by linarith
  refine le_trans (show tax k n b ≤ weight n b*(log (4*len k:ℕ)*((hits k n b).card:ℝ)) by
    unfold tax;rw [←mul_assoc,mul_comm _ (log b)]
    exact mul_le_mul_of_nonneg_right h₄ (by positivity)) ?_
  refine (mul_le_mul_of_nonneg_left (hr.trans h₀) hw).trans ?_
  rw [mul_add]
  apply add_le_add
  · unfold main cost; exact le_of_eq (by ring)
  exact mul_le_of_le_one_left (mul_nonneg (by norm_num)
    (remain_pos _ h.startX.ready _ _)) hw'

lemma bill (hk : 10000000000≤k) (hn : 2^k≤n) (hu : n<2*2^k)
    (cut : ∀ l : ℕ,l≤z ↔ l^8<n) (hd : Sweep.ThetaBands n)
    (h : Inputs k n (X k n) Y z t w (sized n 8) v c (log n) (GN53.Packets.Slice.marked n)) :
    ∑ b∈smallB n,tax k n b ≤ 1891/10000*main k n z := by
  have hs := sum_le_sum fun b hb => unit_tax hk hn hu cut h (b:=b) hb
  rw [sum_add_distrib,←mul_sum] at hs
  have hr : Disjoint z.primesLE (smallB n) := disjoint_left.mpr fun b hb hc =>
    (h.ht b (mem_filter.mp hc).1).not_ge (Nat.mem_primesLE.mp hb).1
  have h₁ := rem_sum h.startX.ready _ _ hr
  have h₂ := remain_mono _ h.startX.ready (union_subset_union (show z.primesLE⊆z.primesLE from Subset.rfl)
    (show smallB n ⊆ GN53.Packets.Slice.marked n from filter_subset _ _)) 1
  have hx : 0 ≤ main k n z := positive _ h.startX.ready h.startX.good.1 1
  have hy := mul_le_mul_of_nonneg_left (cost_sum h.unit hd h.localRate) hx
  unfold main at *
  linarith only [hs,h₁,h₂,h.errX,hy]

#print axioms unit_tax
#print axioms bill
end
end GN53.Narrow
