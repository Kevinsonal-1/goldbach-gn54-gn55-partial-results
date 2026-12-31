import OffsetPairs
import OffsetMoment
namespace GN53.Slots.High
open Finset Packets
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

def momentBudget (D M : ℕ) (W : ℕ → ℕ) (s : ℕ) :=
  2*((D/M+1).choose (s-1))^2 * W (2*s)
def pairBudget (D M : ℕ) (W : ℕ → ℕ) := 2*(D/M+1)*W 2

-- No estimate for an individual residue class appears here. Offsets are
-- actual nonnegative integer distances, bounded by D, and contain zero.
theorem offset_certificate {k n m H h l r j u J L P : ℕ} {W : ℕ → ℕ}
    (hk : 2200 ≤ k) (hm : k ≤ m) (hd : l+(r+1) ≤ k) (hj : j ∈ Icc 1 2)
    (hcop : m.Coprime 3) (hh : 1 ≤ h) (hl : 10*h ≤ L)
    (hu : J*L ≤ u) (hJ : 2*(r+1) ≤ J)
    (hr : (4*h+1)^r * h * (coefficient h)^2 < L^h)
    (hw : ∀ t ∈ Icc 2 (2*h), Uniform (layer k n j) (4*len k+1) (len k) t (W t))
    (hP : u^(h-1)*((m*3^H)*u+P) + costs u J h (momentBudget (len k) (m*3^H) W)
      ≤ u^(h-1)*(layer k n j).card)
    (hT : m*(3^(l+2)-1)*(P + pairBudget (len k) (m*3^H) W) < P^2) :
    Retained k n (l+(r+1)) := by
  have ha : ∀ x ∈ layer k n j, 4*len k+1 ≤ x ∧ x < 4*len k+1+len k := by
    intro x hx
    have h' := (mem_filter.mp (mem_filter.mp hx).1).1
    obtain ⟨h1,h2⟩ := mem_Ioc.mp (mem_filter.mp h').1
    omega
  have hm' : 0 < m := by omega
  have hM : 0 < m*3^H := by positivity
  refine aggregated hk hm hd hj hcop hh hl hu hJ hr
    (pair_offsets hM ha (hw 2 (mem_Icc.mpr (by omega)))) ?_ hP hT
  intro s hs
  obtain ⟨hlo,hhi⟩ := mem_Icc.mp hs
  exact moment_offsets hM (by omega : 0 < s) ha (hw (2*s) (mem_Icc.mpr (by omega)))

#print axioms offset_certificate
end
end GN53.Slots.High

