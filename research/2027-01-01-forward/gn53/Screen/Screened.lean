import RootUniform
import OffsetFixed

/- Finite composition. The arithmetic layer size, packing and energy budgets
   are still assumptions. The offset estimates themselves are now discharged.
   Derived from the GN53 team's OffsetFixed and RootUniform (AI assisted). -/
namespace GN53.Slots.High
open Finset Packets
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000

theorem screened_certificate {k n m H h l r j u J L P R Y : ℕ}
    (hk : 2200 ≤ k) (hm : k ≤ m) (hd : l+(r+1) ≤ k) (hj : j ∈ Icc 1 2)
    (hcop : m.Coprime 3) (hh : 1 ≤ h) (hl : 10*h ≤ L)
    (hu : J*L ≤ u) (hJ : 2*(r+1) ≤ J)
    (hr : (4*h+1)^r * h * (coefficient h)^2 < L^h)
    (hD : len k<n) (hn : n<2*2^k) (ht : 4*(2*h)≤k)
    (hsize : 2*(k+1+(2*(2*h))^2*(k+2)) ≤ k^2)
    (hy : 1≤Y) (hyb : Y<4*len k+1) (hyn : Y^8<n) (hR : 1<R)
    (hcut : 8*((2*(2*h):ℕ):ℝ)*Real.log Y ≤ Real.log R)
    (hP : u^(h-1)*((m*3^H)*u+P) +
       costs u J h (momentBudget (len k) (m*3^H) (Energy.bound k (len k) R Y))
       ≤ u^(h-1)*(layer k n j).card)
    (hT : m*(3^(l+2)-1)*(P + pairBudget (len k) (m*3^H) (Energy.bound k (len k) R Y)) < P^2) :
    Retained k n (l+(r+1)) := by
  refine offset_certificate hk hm hd hj hcop hh hl hu hJ hr ?_ hP hT
  intro t hmem
  have tle := (mem_Icc.mp hmem).2
  refine Energy.layer_uniform j hD hn (by omega) (by omega) ?_ hy hyb hyn hR ?_
  · exact le_trans (by gcongr) hsize
  · have hlog : 0 ≤ Real.log (Y : ℝ) := Real.log_nonneg (by exact_mod_cast hy)
    exact le_trans (by gcongr) hcut

#print axioms screened_certificate
end
end GN53.Slots.High
