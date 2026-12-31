import Safe12
namespace GN53.Arc
open Finset
open scoped Classical
set_option maxHeartbeats 1500000

lemma select {k n H h : ℕ} {A : Finset ℕ} (hk : 20≤k) (hH : 0<H)
    (hn : 16*k^2*H≤n) (hh : H≤h ∧ h≤3*H)
    (ha : A ⊆ pairs k n) (hu : ∀ x∈A, x<n)
    (hg : ∀ x∈A,Good k n H h x)
    (hc : k*3^(k/3-2)<A.card) : target k n := by
  let q := fun x => h*x/n
  have hp : 0<h := by omega
  have hp' : 0<n := lt_of_lt_of_le (by positivity) hn
  have hmap (x : ℕ) (hx : x∈A) : part k h (q x)∈range k := by
    have hq : q x < h := (Nat.div_lt_iff_lt_mul hp').mpr (Nat.mul_lt_mul_of_pos_left (hu _ hx) hp)
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hp).mpr (Nat.mul_lt_mul_of_pos_left hq (by omega)))
  obtain ⟨b,_,hb⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (n:=3^(k/3-2)) hmap (by rw [card_range];exact hc)
  let B := A.filter fun x => part k h (q x)=b
  have sep (x y : ℕ) (hx : x∈B) (hy : y∈B) (he : q x=q y) : x≤y := by
    by_contra! e
    have h₁ := Nat.mul_le_mul_left h (show y+1≤x by omega)
    rw [mul_add,mul_one] at h₁
    have h₂ := Nat.mod_add_div (h*x) n
    have h₃ := Nat.mod_add_div (h*y) n
    unfold q at he
    rw [he] at h₂
    have h₄ := (hg x (mem_filter.mp hx).1).2
    have h₅ := (hg y (mem_filter.mp hy).1).1
    omega
  have hcard : (B.image q).card = B.card := card_image_of_injOn
    (fun x hx y hy he => le_antisymm (sep x y hx hy he) (sep y x hy hx he.symm))
  obtain ⟨v,hv,hf⟩ := tree (k/3-2) (B.image q) (by rw [hcard]; exact hb)
  rw [Nat.sub_add_cancel (show 2≤k/3 by omega)] at hv hf
  have aux (i : ℕ) (hi : i<k/3) : ∃ x∈B,q x=v i := mem_image.mp (hv i hi)
  choose! p hmem hq using aux
  have hm (i : ℕ) (hi : i<k/3) : p i∈A := (mem_filter.mp (hmem i hi)).1
  have aff : Affine (fun i => q (p i)) (k/3) := by
    intro c h₁ h₂ h₃
    apply hf c h₁ h₂
    exact (sum_congr rfl (fun i hi => congrArg (fun y : ℕ => c i*y)
      (hq i (mem_range.mp hi)).symm)).trans h₃
  have hs := safe (p:=p) hk hH hn hh (fun i hi => hg _ (hm i hi))
    (fun i hi => (mem_filter.mp (hmem i hi)).2) aff
  refine ⟨p,?_,bridge hp' (fun i hi => (hu _ (hm i hi)).le) hs⟩
  intro i hi
  obtain ⟨h,h₁,h₂,h₃⟩ := mem_filter.mp (ha (hm i hi))
  exact ⟨h₁,mem_range.mp h,h₂,h₃⟩

#print axioms select
end GN53.Arc
