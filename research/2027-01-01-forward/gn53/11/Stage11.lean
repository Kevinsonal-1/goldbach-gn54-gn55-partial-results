import Range11
namespace GN53.Packets.Slice.Front
open Real Finset Filter Barycenter.BV Chen
open Barycenter.BV.Dynamic.Cut (Range middle_cost)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

def Err (k n z : ℕ) := 10000*remain (X k n) (z.primesLE ∪ marked n) 1 ≤ main k n z

lemma original_error :
    ∀ᶠ k : ℕ in atTop, ∀ n z : ℕ, 2^k ≤ n → n < 2*2^k → Even n →
      (∀ l : ℕ, l ≤ z ↔ l^8<n) → Err k n z := by
  obtain ⟨a,ha⟩ := eventually_atTop.mp Dynamic.Front.pair_error
  filter_upwards [eventually_ge_atTop a,eventually_ge_atTop (10000000000:ℕ)]
    with k ha' hk n z hn hu he cut
  have h₀ : 2200 ≤ k := by omega
  have h₁ : k ≤ len k := by
    have := (width_info h₀).1
    have := (arithmetic h₀).2.1
    have : width k ≤ lower k := Nat.div_le_self _ _
    omega
  have hz := z_bounds hk hn hu cut
  have hz' : 16 ≤ z := le_trans (by norm_num : 16 ≤ 10^8)
    ((Nat.le_mul_of_pos_right (10^8) (by positivity : 0 < (k+1)^3)).trans hz.1)
  have hm : z.primesLE ∪ marked n ⊆ (4*len k).primesLE := by
    refine union_subset (Dynamic.Front.sub_primes hz.2) ?_
    intro i hi
    obtain ⟨_,hp,_,hl,_⟩ := mem_filter.mp (mem_filter.mp hi).1
    exact Nat.mem_primesLE.mpr ⟨by
      by_contra! h
      exact hl.not_ge (Chen.endpoint h₀ hu h).le,hp⟩
  have hr : Ready (X k n) := input (by omega : 4*len k ≤ 5*len k) _ _
  have hd := (logs hk hn hu).2.2.2.2
  have hc := ha (4*len k) (by omega) (5*len k) (level k) z (by omega) (by omega)
    (by unfold level;positivity) hd hz' hz.2 _ (valid_row he z)
  exact le_trans (mul_le_mul_of_nonneg_left (remain_mono _ hr hm 1) (by norm_num :
    (0:ℝ) ≤ 10000)) hc

lemma large_mark {k n z w : ℕ} (h : Large k w) (hn : 2^k ≤ n) (hu : n < 2*2^k)
    (he : Even n) (cut : ∀ l : ℕ, l ≤ z ↔ l^8<n) (herr : Err k n z) :
    log n*(total k n:ℝ) ≤ (∑ i∈marked n,onRoot (X k n) z i) + main k n z/10000 := by
  obtain ⟨hd,hh,_⟩ := size_nat h.1 hn hu
  obtain ⟨hL,_,hL',hH,_⟩ := logs h.1 hn hu
  have hdel := (factors h.1 hn hu he cut).1
  have hx := original_range h hn hu he cut
  have hz := (z_large h hn hu cut).1
  have hp : 0<n := (show 0<2^k by positivity).trans_le hn
  let a := sized n 8
  let b := sized n (24/7)
  have h₀ : log a = log n/8 := sized_log _ _
  have h₁ : log b = log n/(24/7) := sized_log _ _
  have ha : 1<a := one_lt_exp_iff.mpr (by positivity)
  have hb : 0<b := exp_pos _
  have hab : a≤b := (log_le_log_iff (by linarith : 0<a) hb).mp (by linarith)
  have hg (i : ℕ) (hi : i∈marked n) := bounds hp cut hi
  have hk : (10000000000:ℝ) ≤ k := by exact_mod_cast h.1
  have hm : Barycenter.BV.Valid (X k n) (marked n) := by
    intro i hi
    obtain ⟨hr,hpr,_⟩ := mem_filter.mp (mem_filter.mp hi).1
    exact (valid_row he n).1 i (Nat.mem_primesLE.mpr ⟨(mem_range.mp hr).le,hpr⟩)
  have hc := middle_cost (a:=a) (b:=b) hx ha
    (show 3999/1000*log a ≤ log (level k) by linarith)
    (by linarith [log_floor hn]) (by unfold Dynamic.Cut.B;linarith) hb hab
    (marked n) (fun i hi => (hg i hi).1) (fun i hi => (hg i hi).2.1)
    (fun i hi => (hg i hi).2.2) hm
    (fun i hi => local_rate (hm i hi).1 (by have := (hg i hi).1;omega))
  have ht := total_bound (H:=level k) hd hh cut
  change log (4*len k:ℕ)*(total k n:ℝ) ≤ ∑ i∈marked n,onRoot (X k n) z i at ht
  unfold Err main at herr
  unfold main at hdel ⊢
  linarith only [hc,ht,herr,hdel,mul_le_mul_of_nonneg_right hL' (Nat.cast_nonneg (α:=ℝ) (total k n))]

#print axioms original_error
#print axioms large_mark
end
end GN53.Packets.Slice.Front
