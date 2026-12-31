import Branching
/- Multiscale anchor argument following the method of Tian Xia, Lemma 2.1
   (https://doi.org/10.5281/zenodo.25387349), as relayed by the project
   coordinator. Ternary valuations with binary spatial subdivisions. -/
namespace GN53.Slots
open Finset Packets Radial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000

def cell (D m x : ℕ) := (x-(4*D+1))*m/(D+1)
def near (Q : Finset ℕ) (D m a : ℕ) := Q.filter fun x => cell D m x = cell D m a
def bad (Q : Finset ℕ) (D m t : ℕ) :=
  Q.filter fun a => ¬Fresh (near Q D m a) a t

lemma cell_bound {D m x : ℕ} (hm : 0 < m) (hx : x ≤ 5*D+1) : cell D m x < m := by
  apply (Nat.div_lt_iff_lt_mul (Nat.succ_pos D)).mpr
  rw [mul_comm m]
  exact Nat.mul_lt_mul_of_pos_right (by omega) hm

lemma diameter {D m x y : ℕ} (hx : 4*D < x) (hy : 4*D < y)
    (h : cell D m x = cell D m y) : m * Nat.dist x y ≤ D := by
  have aux (u v : ℕ) (hu : 4*D < u) (hv : 4*D < v) (he : cell D m u = cell D m v) :
      m*u ≤ m*v+D := by
    have hu' : (u-(4*D+1))*m < (D+1)*(cell D m u + 1) :=
      Nat.lt_mul_div_succ _ (Nat.succ_pos _)
    have hv' : (D+1)*cell D m v ≤ (v-(4*D+1))*m := Nat.mul_div_le _ _
    rw [he,Nat.sub_mul] at hu'
    rw [Nat.sub_mul] at hv'
    have hh := Nat.mul_le_mul_right m (show 4*D+1 ≤ u by omega)
    have hh' := Nat.mul_le_mul_right m (show 4*D+1 ≤ v by omega)
    rw [mul_add,mul_one] at hu'
    rw [mul_comm m,mul_comm m v]
    omega
  rcases le_total x y with hxy|hyx
  · rw [Nat.dist_eq_sub_of_le hxy,Nat.mul_sub]
    have := aux y x hy hx h.symm
    omega
  · rw [Nat.dist_comm,Nat.dist_eq_sub_of_le hyx,Nat.mul_sub]
    have := aux x y hx hy h
    omega

theorem count_bad {Q : Finset ℕ} {D m : ℕ} (t : ℕ) (hm : 0 < m)
    (hq : ∀ x ∈ Q, x ≤ 5*D+1) : (bad Q D m t).card ≤ m*3^t := by
  have hf : Set.MapsTo (cell D m) (bad Q D m t : Set ℕ) (range m : Set ℕ) :=
    fun x hx => mem_range.mpr (cell_bound hm (hq _ (mem_filter.mp hx).1))
  rw [card_eq_sum_card_fiberwise hf]
  refine (sum_le_sum (g:=fun _ => 3^t) ?_).trans (by simp)
  intro i _
  let A := (bad Q D m t).filter fun x => cell D m x = i
  by_contra! he
  obtain ⟨a,ha,hh⟩ := branching t A he
  obtain ⟨ha,hai⟩ := mem_filter.mp ha
  apply (mem_filter.mp ha).2
  intro S hs
  obtain ⟨x,hx,j,hj,hl⟩ := hh S hs
  obtain ⟨hx,hxi⟩ := mem_filter.mp hx
  exact ⟨x,mem_filter.mpr ⟨(mem_filter.mp hx).1,hxi.trans hai.symm⟩,j,hj,hl⟩

lemma cost_sum (d : ℕ) :
    (∑ t ∈ range d, 2^(d-1-t)*3^t) + 2^d = (3:ℕ)^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ,Nat.add_sub_cancel,Nat.sub_self,pow_zero,one_mul]
    have he : (∑ t ∈ range d, 2^(d-t)*3^t) = 2 * ∑ t ∈ range d, 2^(d-1-t)*3^t := by
      rw [mul_sum]
      refine sum_congr rfl fun i hi => ?_
      have := mem_range.mp hi
      rw [show d-i=d-1-i+1 by omega,pow_succ',mul_assoc]
    rw [he,pow_succ,pow_succ]
    omega

theorem anchor {Q : Finset ℕ} {D d : ℕ} (hq : ∀ x ∈ Q, 4*D < x ∧ x ≤ 5*D+1)
    (hc : 3^d ≤ Q.card) :
    ∃ a ∈ Q, ∀ t < d, ∀ S : Finset ℕ, S.card ≤ t →
      ∃ x ∈ Q, 2^(d-1-t)*Nat.dist a x ≤ D ∧ ∃ j ∉ S, Level (shift a x) j := by
  let B := fun t => bad Q D (2^(d-1-t)) t
  have h : ((range d).biUnion B).card < Q.card := by
    have hs := card_biUnion_le (s:=range d) (t:=B)
    have he := sum_le_sum (s:=range d) (fun t _ => count_bad (Q:=Q) (D:=D) t
      (by positivity : 0 < 2^(d-1-t)) (fun x hx => (hq x hx).2))
    refine (hs.trans he).trans_lt ?_
    have := cost_sum d
    have : 0 < (2:ℕ)^d := by positivity
    omega
  obtain ⟨a,ha,hb⟩ := exists_mem_notMem_of_card_lt_card h
  refine ⟨a,ha,?_⟩
  intro t ht S hs
  have hf : Fresh (near Q D (2^(d-1-t)) a) a t := by
    by_contra hn
    exact hb (mem_biUnion.mpr ⟨t,mem_range.mpr ht,mem_filter.mpr ⟨ha,hn⟩⟩)
  obtain ⟨x,hx,hh⟩ := hf S hs
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  exact ⟨x,hx,diameter (hq _ ha).1 (hq _ hx).1 he.symm,hh⟩
#print axioms anchor
end
end GN53.Slots

