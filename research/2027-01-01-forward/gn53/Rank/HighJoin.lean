import HighRank
import Units
namespace GN53.Slots.High
open Finset Radial Packets
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

-- The lower part of the concatenation uses the same least-level argument as
-- Slots.unique_level, now applied to a congruence rather than to an equality.
lemma vanish_low {t H : ℕ} {r c : ℕ → ℤ} {v : ℕ → ℕ}
    (hr : ∀ i < t, Level (r i) (v i))
    (hb : ∀ i < t, v i < H)
    (hv : ∀ i < t, ∀ j < t, v i = v j → i = j)
    (hc : ∀ i < t, |c i| ≤ 2)
    (hz : (3:ℤ)^H ∣ ∑ i ∈ range t, c i*r i) : ∀ i < t, c i = 0 := by
  intro i hi
  by_contra hi'
  obtain ⟨j,hj,hmin⟩ := exists_min_image ((range t).filter fun i => c i ≠ 0) v
    ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,hi'⟩⟩
  obtain ⟨hj,hne⟩ := mem_filter.mp hj
  have h : (3:ℤ)^(v j+1) ∣ ∑ i ∈ (range t).erase j, c i*r i := by
    refine dvd_sum ?_
    intro l hl
    obtain ⟨hlj,hl'⟩ := mem_erase.mp hl
    have hlt := mem_range.mp hl'
    by_cases h0 : c l = 0
    · rw [h0,zero_mul]
      exact dvd_zero _
    have hle := hmin l (mem_filter.mpr ⟨hl',h0⟩)
    have hne' : v l ≠ v j := fun h' => hlj (hv l hlt j (mem_range.mp hj) h')
    exact dvd_mul_of_dvd_right ((pow_dvd_pow 3 (by omega : v j+1 ≤ v l)).trans (hr l hlt).1) _
  rw [← add_sum_erase _ _ hj] at hz
  have hh := (pow_dvd_pow (3:ℤ) (show v j+1 ≤ H from hb j (mem_range.mp hj))).trans hz
  apply hne
  exact cancel3 (hr j (mem_range.mp hj)) (hc j (mem_range.mp hj)) ((dvd_add_left h).mp hh)

def concat (p q : ℕ → ℕ) (l i : ℕ) : ℕ := if i < l then p i else q (i-l)

lemma concat_sum {G : Type} [AddCommMonoid G] (p q : ℕ → ℕ) (l t : ℕ)
    (f : ℕ → ℕ → G) :
    (∑ i ∈ range (l+t), f i (concat p q l i)) =
      (∑ i ∈ range l, f i (p i)) + ∑ i ∈ range t, f (l+i) (q i) := by
  rw [sum_range_add]
  congr 1
  · exact sum_congr rfl fun i hi => by simp [concat,mem_range.mp hi]
  · exact sum_congr rfl fun i _ => by simp [concat]

lemma concat_free {p q v : ℕ → ℕ} {a l t H : ℕ}
    (hr : ∀ i < l, Level (shift a (p i)) (v i))
    (hb : ∀ i < l, v i < H)
    (hv : ∀ i < l, ∀ j < l, v i = v j → i = j)
    (hd : ∀ i < t, (3:ℤ)^H ∣ shift a (q i)) (hf : Free a t q) :
    Free a (l+t) (concat p q l) := by
  intro c hc hz
  rw [concat_sum p q l t (fun i x => c i * shift a x)] at hz
  have ht : (3:ℤ)^H ∣ ∑ i ∈ range t, c (l+i)*shift a (q i) :=
    dvd_sum fun i hi => dvd_mul_of_dvd_right (hd i (mem_range.mp hi)) _
  have hl := vanish_low hr hb hv (c:=c) (fun i hi => hc i (by omega))
    ((dvd_add_left ht).mp (hz.symm ▸ dvd_zero _))
  rw [sum_eq_zero (s:=range l) (f:=fun i => c i * shift a (p i))
    (fun i hi => by rw [hl i (mem_range.mp hi),zero_mul]),zero_add] at hz
  intro i hi
  by_cases h : i < l
  · exact hl _ h
  have hh := hf (fun j => c (l+j)) (fun j hj => hc _ (by omega)) hz (i-l) (by omega)
  simpa [Nat.add_sub_of_le (by omega : l ≤ i)] using hh

lemma free_affine {p : ℕ → ℕ} {a t : ℕ} (hf : Free a t p) : Affine p t := by
  intro c hc hsum hw
  exact hf c hc (by simp only [shift,mul_sub,sum_sub_distrib,←sum_mul,hsum,hw,zero_mul,sub_zero])

#print axioms concat_free
end
end GN53.Slots.High
