import Apply
import Compact
import Bands
open Finset Filter GN53.Packets GN53.Packets.Chen
open scoped Classical
noncomputable section
namespace GN53.ChenGrid
set_option maxHeartbeats 1900000

def Selected (k n : ℕ) (P : ℕ → Prop) :=
  ∃ p : ℕ → ℕ,
    (∀ i < k/3, p i ∈ keep k n ∧ 5 ≤ p i ∧ p i < 2^k/2 ∧ (p i).Prime ∧ P (p i)) ∧
    ∀ r ≥ 2^k, FullGap k r p

lemma choose {k n : ℕ} (hk : 2200 ≤ k) (P : ℕ → Prop) [DecidablePred P]
    (hc : k*limit k < ((keep k n).filter P).card) :
    Selected k n P := by
  obtain ⟨hd,hu⟩ := all_scale (by omega : 20 ≤ k)
  have hD : k ≤ len k := (Nat.le_succ _).trans ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans hd)
  let D := len k
  let A := (keep k n).filter P
  let W := D/k+1
  have hw : 0 < W := Nat.succ_pos _
  have hw' : D < k*W := Nat.lt_mul_div_succ _ (by omega)
  have hw'' : k*W ≤ D+k := by
    unfold W
    rw [mul_add,mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
  let f := fun p : ℕ => (p-4*D-1)/W
  have hs (p : ℕ) (hp : p ∈ A) : 4*D < p ∧ p ≤ 5*D ∧ p.Prime := by
    obtain ⟨hi,hpr,_⟩ := mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1
    exact ⟨(mem_Ioc.mp hi).1,(mem_Ioc.mp hi).2,hpr⟩
  have hmap : ∀ p ∈ A, f p ∈ range k := by
    intro p hp
    have := hs p hp
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hw).mpr (by omega))
  obtain ⟨j,hj,hc'⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to (n:=limit k)
    hmap (by rw [card_range]; exact hc)
  have hi := Nat.mul_le_mul_right W (mem_range.mp hj : j+1 ≤ k)
  rw [Nat.succ_mul] at hi
  let L := 4*D+1+j*W
  have hl : 2*(k/3)*W+k ≤ L := by
    have h := Nat.mul_le_mul_right W (show 2*(k/3) ≤ k by omega)
    unfold L D at *
    omega
  have h₁ : k+2*(k/3)*(L+W) ≤ 2^k := by
    have h : L+W ≤ 7*len k := by unfold L D at *;omega
    have hh := Nat.mul_le_mul (show 2*(k/3) ≤ k+1 by omega) h
    linarith only [hh,hu,hD,show 0 ≤ k*len k by positivity]
  obtain ⟨p,hp,hg⟩ := Compact.local_gap (by omega : 0 < k) (by omega : 2 ≤ k/3) hl h₁
    (A:=A.filter (fun u => f u = j)) (by
      intro u h
      obtain ⟨ha,he⟩ := mem_filter.mp h
      have := hs u ha
      have h₃ : f u * W ≤ u-4*D-1 := Nat.div_mul_le_self _ _
      have h₄ : u-4*D-1 < W*(f u+1) := Nat.lt_mul_div_succ _ hw
      rw [he,mul_add,mul_one,mul_comm W] at h₄
      rw [he] at h₃
      unfold L
      omega) hc'
  refine ⟨p,?_,hg⟩
  intro i hii
  have ha := (mem_filter.mp (hp i hii)).1
  obtain ⟨hh,hb,hpr⟩ := hs _ ha
  have hh' : 16*D ≤ 2^k := by
    unfold D
    linarith only [hu,show 0 ≤ k*len k by positivity]
  unfold D at hh hb hh'
  exact ⟨(mem_filter.mp ha).1,by omega,by omega,hpr,(mem_filter.mp ha).2⟩

theorem homogeneous :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, 2^k ≤ n → n < 2*2^k → Even n →
      Selected k n (fun p => (n-p).Prime) ∨
      (len k ≤ 256000*(k+1)^2*(products k n).card ∧ Selected k n (Two n)) := by
  filter_upwards [fixed_window,eventually_ge_atTop (30000:ℕ)] with k h hk n hn hu he
  by_cases ht : k*limit k < (exacts k n).card
  · exact Or.inl (choose (by omega) (fun p => (n-p).Prime) ht)
  have hc := (h n hn hu he).1
  have hh := large_room hk
  have hm : 1 ≤ mult k := Nat.one_le_pow _ _ (by decide : 0<2)
  have hb : 2*(k*limit k) < (keep k n).card := by
    by_contra! h₀
    rw [mul_assoc 2] at hh
    exact hh.not_ge (hc.trans (Nat.mul_le_mul_left _ (h₀.trans (Nat.le_mul_of_pos_left _ hm))))
  have ht' : (keep k n).card ≤ (exacts k n).card + (products k n).card := by
    have hs : keep k n ⊆ exacts k n ∪ products k n := by
      intro p hp
      by_cases hu : (n-p).Prime
      · exact mem_union_left _ (mem_filter.mpr ⟨hp,hu⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨hp,split_keep hp hu⟩)
    exact (card_le_card hs).trans (card_union_le _ _)
  refine Or.inr ⟨?_,choose (by omega) _ (by change k*limit k < (products k n).card; omega)⟩
  have hh' := Nat.mul_le_mul_left (128000*(k+1)^2) (by omega :
    (keep k n).card ≤ 2*(products k n).card)
  linarith only [hc,hh']

#print axioms choose
#print axioms homogeneous
end GN53.ChenGrid


