import Grid14
namespace GN53.Narrow
open Real Finset Filter GN53.Packets GN53.Packets.Chen GN53.Packets.Slice GN53.Packets.Slice.Front GN53.ChenGrid
open Barycenter.BV
open Barycenter.BV.Dynamic.Cut (depth)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
variable {k n z a b i : ℕ}

lemma cost_sum (hn : 0<log n) (hd : Sweep.ThetaBands n)
    (hr : ∀ b∈marked n,rate (X k n) b ≤ 100001/100000*(1/(b:ℝ))) :
    ∑ b∈smallB n,cost k n b ≤ 189/1000 := by
  rw [←sum_fiberwise_of_maps_to (fun b (hb : b∈smallB n) => in_grid hn hb)]
  refine le_trans (sum_le_sum ?_) debit
  intro i hi
  obtain ⟨h₀,h₁⟩ := mem_Ico.mp hi
  let T := (smallB n).filter fun b => levelBin n b=i
  have hs : T ⊆ primes n i := by
    intro b hb
    obtain ⟨h,h'⟩ := mem_filter.mp hb
    obtain ⟨h₂,h₃,_⟩ := mem_filter.mp (mem_filter.mp (mem_filter.mp h).1).1
    exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨(mem_range.mp h₂).le,h₃⟩,h'⟩
  have ht : ∑ b∈T,1/(b:ℝ) ≤ 100001/100000/(i:ℝ) :=
    le_trans (sum_le_sum_of_subset_of_nonneg hs (fun b _ _ => by positivity)) (hd i (by omega))
  have hq : 0≤poly i := by
    have h := quad h₁ (le_refl _)
    have := h.2
    exact (by positivity : 0≤1/(3948/1000-((i:ℝ)+1)/3072)).trans h.1
  refine le_trans (sum_le_sum (fun b (h : b∈T) => cost_term hn (mem_filter.mp h).1
    (mem_filter.mp h).2 (hr b (mem_filter.mp (mem_filter.mp h).1).1))) ?_
  rw [←mul_sum]
  refine (mul_le_mul_of_nonneg_left ht (by positivity)).trans ?_
  have hf := mul_le_mul_of_nonneg_right (Sweep.fee h₀) hq
  unfold coef
  linarith only [hf]

#print axioms cost_sum
end
end GN53.Narrow
