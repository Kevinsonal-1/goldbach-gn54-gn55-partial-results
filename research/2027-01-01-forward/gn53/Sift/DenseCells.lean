import HighFixed
import LocalEnergy
namespace GN53.Slots.High
open Finset Packets
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000

lemma dense_cell {k u J h r L : ℕ} {Q : Finset ℕ} (hs : InBand k Q)
    (hh : 1 ≤ h) (hu : J*L ≤ u) (hj : 2*(r+1) ≤ J)
    (hg : Good Q u J h) :
    ∃ U ⊆ Q, L ≤ U.card ∧
      (∀ x ∈ U, ∀ y ∈ U, 2*((r+1)*Nat.dist x y) ≤ len k) ∧ energy U h ≤ h*U.card^h := by
  have hJ : 0 < J := by omega
  let f := cell (len k) J
  let C := fun i => Q.filter fun x => f x = i
  obtain ⟨i,_,hi⟩ := exists_max_image (range J) (fun i => (C i).card)
    ⟨0,mem_range.mpr hJ⟩
  have hmap : Set.MapsTo f (Q : Set ℕ) (range J : Set ℕ) :=
    fun x hx => mem_range.mpr (cell_bound hJ (hs x hx).2)
  have hd : Q.card ≤ J*(C i).card := by
    rw [card_eq_sum_card_fiberwise hmap]
    exact (sum_le_sum (g:=fun _ => (C i).card) hi).trans (by simp)
  have hs' : C i ⊆ Q := filter_subset _ _
  refine ⟨C i,hs',le_of_mul_le_mul_left (hu.trans (hg.1.trans hd)) hJ,?_,
    dense_energy hh hJ hg hs' hd⟩
  intro x hx y hy
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right _ hj).trans
    (diameter (hs x (hs' hx)).1 (hs y (hs' hy)).1
      ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm))

def bucket (A : Finset ℕ) (M b : ℕ) := A.filter fun x => x%M = b

lemma total_points (A : Finset ℕ) {M : ℕ} (hm : 0 < M) :
    ∑ b ∈ range M, (bucket A M b).card = A.card := by
  exact (card_eq_sum_card_fiberwise (f:=fun x => x%M)
    (fun x _ => mem_range.mpr (Nat.mod_lt _ hm))).symm

theorem fixed_good {k n m H h l r j u J L : ℕ} {X : Finset ℕ}
    (hk : 2200 ≤ k) (hm : k ≤ m) (hd : l+(r+1) ≤ k) (hj : j ∈ Icc 1 2)
    (hc : m*(3^(l+2)-1) < X.card) (hcop : m.Coprime 3)
    (hh : 1 ≤ h) (hl : 10*h ≤ L) (hu : J*L ≤ u) (hJ : 2*(r+1) ≤ J)
    (hr : (4*h+1)^r * h * (coefficient h)^2 < L^h)
    (hg : ∀ b ∈ X, Good (bucket (layer k n j) (m*3^H) b) u J h) :
    Retained k n (l+(r+1)) := by
  let V := bucket (layer k n j) (m*3^H)
  have hs (b : ℕ) : InBand k (V b) := by
    intro x hx
    have hh' := (mem_filter.mp (mem_filter.mp hx).1).1
    obtain ⟨h1,h2⟩ := mem_Ioc.mp (mem_filter.mp (mem_filter.mp hh').1).1
    exact ⟨h1,by omega⟩
  have he := fun b hb => dense_cell (hs b) hh hu hJ (hg b hb)
  choose! B hB hL hdist hE using he
  apply bucket_certificate (H:=H) (h:=h) (B:=B) hk hm hd hj hc hcop
  intro b hb
  refine ⟨card_pos.mp (by have := hL b hb; omega),
    fun x hx => (mem_filter.mp (hB b hb hx)).1,
    fun x hx => (mem_filter.mp (hB b hb hx)).2,
    hdist b hb,hE b hb,dense_threshold hh hl (hL b hb) hr⟩

#print axioms dense_cell
#print axioms fixed_good
end
end GN53.Slots.High

