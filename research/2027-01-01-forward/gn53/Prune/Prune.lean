import Separate11
import PairSelect
namespace GN53.Slots
open Finset Packets Radial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

def keyCell (k j x : ℕ) := (cell (len k) k x, x % 3^(j+1))
def room (Q : Finset ℕ) (k j x : ℕ) :=
  Q.filter fun y => keyCell k j y = keyCell k j x
def thin (Q : Finset ℕ) (k n z j : ℕ) :=
  Q.filter fun x => (room Q k j x).card*(3^j*z) ≤ 2*k*n

variable {Q : Finset ℕ} {k n z : ℕ}

lemma thin_bound (hk : 0<k) (hb : InBand k Q) (n z j : ℕ) :
    (thin Q k n z j).card*z ≤ 6*k^2*n := by
  let T := thin Q k n z j
  let S := (range k) ×ˢ (range (3^(j+1)))
  have hf : Set.MapsTo (keyCell k j) (T : Set ℕ) (S : Set (ℕ × ℕ)) := by
    intro x hx
    exact mem_product.mpr ⟨mem_range.mpr (cell_bound hk (hb x (mem_filter.mp hx).1).2),
      mem_range.mpr (Nat.mod_lt _ (by positivity))⟩
  have hg : T.card*(3^j*z) ≤ S.card*(2*k*n) := by
    rw [card_eq_sum_card_fiberwise hf,sum_mul]
    conv_rhs => rw [←smul_eq_mul,←sum_const]
    refine sum_le_sum ?_
    intro i _
    let A := T.filter fun x => keyCell k j x=i
    by_cases h : A.Nonempty
    · obtain ⟨x,hx⟩ := h
      obtain ⟨ht,hi⟩ := mem_filter.mp hx
      have hs : A ⊆ room Q k j x := by
        intro y hy
        obtain ⟨hy',hy''⟩ := mem_filter.mp hy
        exact mem_filter.mpr ⟨(mem_filter.mp hy').1,hy''.trans hi.symm⟩
      exact (Nat.mul_le_mul_right _ (card_le_card hs)).trans (mem_filter.mp ht).2
    · change A.card * _ ≤ _
      simp [not_nonempty_iff_eq_empty.mp h]
  unfold S at hg
  rw [card_product,card_range,card_range,pow_succ] at hg
  change T.card * z ≤ _
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (3:ℕ)^j)
  linarith only [hg]

def waste (k n z : ℕ) := 6*k^3*n/z

theorem prune (hk : 2200≤k) (hb : InBand k Q) (hu : n<2*2^k) (hz : 4*k<z) :
    ∃ B ⊆ Q, Q.card ≤ B.card + waste k n z ∧
      ∀ x ∈ B, ∀ j : ℕ, 2*k*n < (room Q k j x).card*(3^j*z) := by
  let T := (range k).biUnion (thin Q k n z)
  have hz0 : 0<z := by omega
  have hd : T.card ≤ waste k n z := by
    apply (Nat.le_div_iff_mul_le hz0).mpr
    refine (Nat.mul_le_mul_right z (show T.card ≤ _ from card_biUnion_le)).trans ?_
    rw [sum_mul]
    refine (sum_le_sum fun j _ => thin_bound (by omega : 0<k) hb n z j).trans ?_
    rw [sum_const,card_range,smul_eq_mul]
    exact le_of_eq (by ring)
  refine ⟨Q \ T,sdiff_subset,?_,?_⟩
  · have h : Q ⊆ (Q \ T) ∪ T := by
      intro x hx
      by_cases hx' : x∈T
      · exact mem_union_right _ hx'
      exact mem_union_left _ (mem_sdiff.mpr ⟨hx,hx'⟩)
    exact (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add_left hd _))
  intro x hx j
  obtain ⟨hx',ht⟩ := mem_sdiff.mp hx
  by_cases hj : j < k
  · exact lt_of_not_ge fun h => ht (mem_biUnion.mpr
      ⟨j,mem_range.mpr hj,mem_filter.mpr ⟨hx',h⟩⟩)
  have hle : 2^k ≤ 3^j := (Nat.pow_le_pow_left (by decide : 2 ≤ 3) k).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  have hc : 0 < (room Q k j x).card := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx',rfl⟩⟩
  refine lt_of_lt_of_le ?_ (Nat.le_mul_of_pos_left _ hc)
  linarith only [Nat.mul_le_mul_left (2*k) hu.le,Nat.mul_le_mul_right (4*k) hle,
    Nat.mul_lt_mul_of_pos_left hz (by positivity : 0<3^j)]
#print axioms prune
end
end GN53.Slots

