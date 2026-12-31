import BonusTwo
import Join11
import Comparison
namespace GN53.Slots
open Finset Packets Packets.Chen Packets.Slice.Front Filter
open scoped Topology
noncomputable section

def cutAt (n e : ℕ) := Nat.findGreatest (fun i => i^e < n) n

lemma cutAt_spec {n e : ℕ} (hn : 0 < n) (he : 0 < e) (l : ℕ) :
    l ≤ cutAt n e ↔ l^e < n := by
  have h : (cutAt n e)^e < n :=
    Nat.findGreatest_spec (P:=fun i => i^e < n) (Nat.zero_le n) (by simpa [he.ne'] using hn)
  exact ⟨fun hl => (Nat.pow_le_pow_left hl e).trans_lt h,fun hl =>
    Nat.le_findGreatest ((Nat.le_self_pow he.ne' l).trans hl.le) hl⟩

def Ratio (k n : ℕ) := Compare k n (cutAt n 8) (cutAt n 6)
def twoRule (k n : ℕ) : Rule := fun d p =>
  ∀ i < d, 5 ≤ p i ∧ p i < 2^k/2 ∧ (p i).Prime ∧ 1 < n-p i ∧
    (fac n (p i)).length ≤ 2
def twoMax (k n : ℕ) := capacity k n (twoRule k n)

theorem ratio_count :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, 2^k ≤ n → n < 2*2^k → Even n → Ratio k n →
      len k ≤ 128000*(k+1)^2*(keep k n).card := by
  filter_upwards [one_comparison] with k h n hn hu he hr
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hn
  exact (h n _ _ hn hu he (cutAt_spec hn0 (by decide)) (cutAt_spec hn0 (by decide)) hr).1.2

theorem two_capacity {k n : ℕ} (hk : 2200 ≤ k) (hn : 2^k ≤ n) (hu : n < 2*2^k)
    (h : Retained k n (boosted 4000 k)) :
    boosted 4000 k ≤ twoMax k n ∧ feasible k n (twoRule k n) (twoMax k n) ∧
    (∀ d, feasible k n (twoRule k n) d → d ≤ twoMax k n) ∧
    k * 3^(twoMax k n) ≤ n := by
  obtain ⟨j,hj,p,hp,hg⟩ := h
  have hf : twoRule k n (boosted 4000 k) p := by
    intro i hi
    obtain ⟨hl,hN,_,_,hpr,hq,_,_,ht,_⟩ := hp i hi
    exact ⟨hl,hN,hpr,hq,ht.le.trans (mem_Icc.mp hj).2⟩
  have hs : slots k ≤ boosted 4000 k := Nat.le_add_right _ _
  have hx : feasible k n (twoRule k n) (slots k) :=
    ⟨p,fun i hi => hf i (hi.trans_le hs),gap_prefix hs (hg n hn)⟩
  have hm := is_max hk hn hu hx
  exact ⟨hm.2.2.1 _ ⟨p,hf,hg n hn⟩,hm.2⟩

-- Only the remaining main-mass comparison is assumed, at the exact cutoffs.
theorem ratio_two :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, 2^k ≤ n → n < 2*2^k → Even n → Ratio k n →
      Retained k n (boosted 4000 k) ∧ boosted 4000 k ≤ twoMax k n ∧
      feasible k n (twoRule k n) (twoMax k n) ∧
      (∀ d, feasible k n (twoRule k n) d → d ≤ twoMax k n) ∧
      k * 3^(twoMax k n) ≤ n := by
  filter_upwards [ratio_count,high_enough 4000,eventually_ge_atTop (2200:ℕ)]
    with k h hh hk n hn hu he hr
  have hc := retained_bonus hk hh (h n hn hu he hr)
  exact ⟨hc,two_capacity hk hn hu hc⟩

theorem two_rate {n : ℕ → ℕ} (h : ∀ᶠ k : ℕ in atTop,
    2^k ≤ n k ∧ n k < 2*2^k ∧ Even (n k) ∧ Ratio k (n k)) :
    Tendsto (fun k => (twoMax k (n k):ℝ)/k) atTop (𝓝 (Real.logb 3 2)) := by
  apply optimal_rate
  filter_upwards [h,ratio_two] with k hs hh
  obtain ⟨hn,hu,he,hr⟩ := hs
  obtain ⟨_,hl,⟨p,_,hg⟩,_⟩ := hh (n k) hn hu he hr
  exact ⟨(Nat.le_add_right _ _).trans hl,n k,p,hn,hu,hg⟩

#print axioms ratio_count
#print axioms ratio_two
#print axioms two_rate
end
end GN53.Slots
