import DropBins
import DenseCells
namespace GN53.Slots.High
open Finset Packets
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000

def pairsIn (A : Finset ℕ) (M : ℕ) := offdiag (bucket A M) (range M)
def momentIn (A : Finset ℕ) (M s : ℕ) := deviation (bucket A M) (range M) s

-- The input counts are global over all residues; no regularity of an individual
-- bucket and no distribution estimate for its spatial subdivisions is required.
theorem aggregated {k n m H h l r j u J L P R : ℕ} {V : ℕ → ℕ}
    (hk : 2200 ≤ k) (hm : k ≤ m) (hd : l+(r+1) ≤ k) (hj : j ∈ Icc 1 2)
    (hcop : m.Coprime 3) (hh : 1 ≤ h) (hl : 10*h ≤ L)
    (hu : J*L ≤ u) (hJ : 2*(r+1) ≤ J)
    (hr : (4*h+1)^r * h * (coefficient h)^2 < L^h)
    (hR : pairsIn (layer k n j) (m*3^H) ≤ R)
    (hV : ∀ s ∈ Icc 2 h, momentIn (layer k n j) (m*3^H) s ≤ V s)
    (hP : u^(h-1)*((m*3^H)*u+P) + costs u J h V ≤ u^(h-1)*(layer k n j).card)
    (hT : m*(3^(l+2)-1)*(P+R) < P^2) :
    Retained k n (l+(r+1)) := by
  let A := layer k n j
  let M := m*3^H
  let B := bucket A M
  let I := range M
  let X := surviving B I u J h
  have hpos : 0 < u := by
    have : 0 < J := by omega
    have : 0 < L := by omega
    exact lt_of_lt_of_le (by positivity) hu
  have hp : P ≤ ∑ b ∈ X, (B b).card := by
    apply keep_points hpos
    have hm' : 0 < m := by omega
    have ht : (∑ b ∈ I, (B b).card) = A.card := total_points A (by unfold M; positivity)
    rw [ht,show I.card = M from card_range M]
    refine le_trans (Nat.add_le_add_left ?_ _) hP
    exact sum_le_sum fun s hs => Nat.mul_le_mul_left _ (hV s hs)
  have hc : m*(3^(l+2)-1) < X.card := by
    exact many_bins (filter_subset _ _ : X ⊆ I) hp
      ((Nat.mul_le_mul_left _ (Nat.add_le_add_left hR P)).trans_lt hT)
  exact fixed_good (H:=H) hk hm hd hj hc hcop hh hl hu hJ hr
    (fun _ hb => (mem_filter.mp hb).2)

#print axioms aggregated
end
end GN53.Slots.High
