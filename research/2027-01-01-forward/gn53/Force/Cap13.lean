import Short13
import Bands13
namespace GN53.Sweep
open Real Finset Filter GN53.Packets GN53.Packets.Slice.Front GN53.ChenGrid
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {k n z a b : ℕ}

open GN53.ChenMean
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_apply_prime)

lemma dominate (ha : a∈cof n) :
    flow k n a ≤ Chebyshev.psi ((top k n:ℝ)/a) - Chebyshev.psi ((low k n:ℝ)/a) := by
  have ap := (mem_filter.mp ha).2.pos
  have ha' : 0<a := by omega
  have hh (b : ℕ) (hb : b∈columns k n a) : low k n/a < b ∧ b ≤ top k n/a := by
    obtain ⟨p,hl,hu,_,hp,he,_⟩ := is_pair ha hb
    have hpos := Nat.mul_pos ha' hp.pos
    rw [Nat.div_lt_iff_lt_mul ha',Nat.le_div_iff_mul_le ha',mul_comm b a]
    unfold low top
    omega
  have hd : Disjoint (columns k n a) (Ioc 0 (low k n/a)) :=
    disjoint_left.mpr fun b hb hl => (hh b hb).1.not_ge (mem_Ioc.mp hl).2
  have hs : columns k n a ∪ Ioc 0 (low k n/a) ⊆ Ioc 0 (top k n/a) := by
    intro b hb
    rcases mem_union.mp hb with h|h
    · exact mem_Ioc.mpr ⟨(Nat.mem_primesLE.mp (mem_filter.mp h).1).2.pos,(hh b h).2⟩
    exact Ioc_subset_Ioc le_rfl (Nat.div_le_div_right (show low k n ≤ top k n by
      unfold top low;omega)) h
  have hr : flow k n a = ∑ b∈columns k n a,vonMangoldt b := by
    exact sum_congr rfl fun b hb =>
      (vonMangoldt_apply_prime (Nat.mem_primesLE.mp (mem_filter.mp hb).1).2).symm
  simp only [hr,Chebyshev.psi,Nat.floor_natCast,Nat.floor_div_natCast]
  rw [le_sub_iff_add_le,←sum_union hd]
  exact sum_le_sum_of_subset_of_nonneg hs fun i _ _ => vonMangoldt_nonneg

theorem cap : ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, 2^k≤n → n<2*2^k →
    ∀ a∈cof n, flow k n a ≤ 10001/10000*((len k:ℝ)/a) := by
  filter_upwards [GN53.Sweep.short_psi,eventually_ge_atTop (2200:ℕ)] with k h hk n hn hu a ha
  by_cases he : (columns k n a).Nonempty
  · obtain ⟨b,hb⟩ := he
    obtain ⟨p,_,_,_,_,_,hr,_⟩ := is_pair ha hb
    let m := 2^(k/9)
    have h₂ : 2≤ m := by
      exact show 2^1≤(2:ℕ)^(k/9) from Nat.pow_le_pow_right (by decide) (by omega)
    have h₃ : n≤ m^10 := by
      unfold m;rw [←pow_mul]
      rw [mul_comm,←pow_succ] at hu
      exact hu.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
    have h₄ : 2*m≤b := by
      by_contra! ht
      have hh := Nat.pow_lt_pow_left ht (show 8 ≠ 0 by decide)
      unfold m at hh
      rw [mul_comm,←pow_succ,←pow_mul] at hh
      exact (hn.trans hr).not_gt (hh.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    have hl := (scale hk hn hu).2.2.2.2.2.2.2
    have he' := Nat.mul_le_mul_left a h₄
    rw [←mul_assoc,mul_comm a 2,mul_assoc] at he'
    exact (dominate ha).trans (h n hn hu a m (mem_filter.mp ha).2.pos.le h₂ h₃
      (by have := (mem_filter.mp hb).2.1;omega))
  rw [flow,not_nonempty_iff_eq_empty.mp he,sum_empty]
  positivity

#print axioms dominate
#print axioms cap
end
end GN53.Sweep
