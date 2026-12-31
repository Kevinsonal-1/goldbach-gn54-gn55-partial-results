import Core9

namespace GN53.Packets.Chen
open Finset Radial
set_option maxHeartbeats 1300000

def duals (n A D : ℕ) :=
  (Ioc A (A+D)).filter fun p => p.Prime ∧ (n-p).Prime

theorem sliding {k n A D m : ℕ} (hk : 20 ≤ k) (hn : 2^k ≤ n)
    (hm : 0 < m) (hA : 2*(k/3)*(D/m+1)+k ≤ A+1)
    (hu : k + 2*(k/3)*(A+1+D+m) ≤ 2^k)
    (hc : m * limit k < (duals n A D).card) : target k n := by
  let W := D/m+1
  have hW : 0 < W := Nat.succ_pos _
  have h₁ : D < m*W := Nat.lt_mul_div_succ _ hm
  have h₂ : m*W ≤ D+m := by
    unfold W
    rw [mul_add,mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
  let f := fun p : ℕ => (p-(A+1))/W
  have info (p : ℕ) (hp : p ∈ duals n A D) : A < p ∧ p ≤ A+D ∧ p ∈ pairs k n := by
    obtain ⟨hi,hpr,hq⟩ := mem_filter.mp hp
    obtain ⟨hl,hg⟩ := mem_Ioc.mp hi
    have ht := Nat.mul_le_mul_right (A+1+D+m) (show 2 ≤ 2*(k/3) by omega)
    exact ⟨hl,hg,mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,hpr,hq⟩⟩
  have hmap : ∀ p ∈ duals n A D, f p ∈ range m := by
    intro p hp
    have := info p hp
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hW).mpr (by omega))
  obtain ⟨i,hi,hh⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to (n:=limit k)
    hmap (by rw [card_range]; exact hc)
  let L := A+1 + i*W
  have hi' := Nat.mul_le_mul_right W (mem_range.mp hi : i+1 ≤ m)
  rw [Nat.succ_mul] at hi'
  have hlo : 2*(k/3)*W+k ≤ L := hA.trans (Nat.le_add_right _ _)
  have hup : k + 2*(k/3)*(L+W) ≤ 2^k := by
    have hl : L+W ≤ A+1+D+m := by unfold L; omega
    exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hl) _) hu
  have hs : (duals n A D).filter (fun x => f x = i) ⊆ band k n 0 L W := by
    intro p hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    obtain ⟨hl,_,hm'⟩ := info p hp
    have h₃ : f p * W ≤ p-(A+1) := Nat.div_mul_le_self _ _
    have h₄ : p-(A+1) < W*(f p+1) := Nat.lt_mul_div_succ _ hW
    rw [he,mul_add,mul_one,mul_comm W] at h₄
    rw [he] at h₃
    refine mem_filter.mpr ⟨hm',?_⟩
    unfold L
    omega
  obtain ⟨p,hp,hb,hsep⟩ := local_count (by omega : 0 < k) (by omega : 2 ≤ k/3)
    hlo hup (hh.trans_le (card_le_card hs))
  exact zero hn hn ⟨p,hp,by omega,hsep⟩

lemma all_scale {k : ℕ} (hk : 20 ≤ k) :
    (k+1)^2 ≤ len k ∧ 16*(k+1)*len k ≤ 2^k := by
  have hg : (k+1)^2*(32*(k+2)) ≤ 2*2^k := by
    induction k,hk using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      rw [pow_succ (2:ℕ) k]
      have hh : 20*k ≤ k^2 := by
        rw [sq]
        exact Nat.mul_le_mul_right _ hk
      linarith only [ih,hk,hh,show 0 ≤ k^3 by positivity]
  have hs := step_bounds k
  have hp : 0 < step k := by omega
  constructor
  · apply (Nat.le_div_iff_mul_le (by positivity : 0 < 32*step k)).mpr
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 32 hs.2)).trans hg
  · have hw : 32*step k*len k ≤ XL k := Nat.mul_div_le _ _
    have h₁ := Nat.mul_le_mul_right (len k) (Nat.mul_le_mul_left 32 hs.1)
    unfold XL at hw
    linarith only [hw,h₁]

theorem all_blocks {k n : ℕ} (hk : 20 ≤ k) (hn : 2^k ≤ n)
    (hc : (k/6+1)*limit k < (duals n (4*len k) (len k)).card) : target k n := by
  obtain ⟨hd,hu⟩ := all_scale hk
  have hk' : k+1 ≤ len k := (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans hd
  let m := k/6+1
  have hm : 0 < m := Nat.succ_pos _
  have hm' : m ≤ k := by unfold m; omega
  apply sliding hk hn hm _ _ hc
  · let W := len k/m+1
    have hl : k+1 ≤ len k/m := by
      apply (Nat.le_div_iff_mul_le hm).mpr
      rw [sq] at hd
      exact (Nat.mul_le_mul_left _ (by omega : m ≤ k+1)).trans hd
    have hh : m*W ≤ len k+m := by
      unfold W
      rw [mul_add,mul_one]
      exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
    have h₁ := Nat.mul_le_mul_right W (show 2*(k/3)+2 ≤ 4*m by unfold m; omega)
    have h₂ : k + 4*m ≤ 2*W := by unfold W m at *; omega
    change 2*(k/3)*W + k ≤ 4*len k+1
    linarith only [hh,h₁,h₂]
  · have h₁ := Nat.mul_le_mul (show 2*(k/3) ≤ k+1 by omega)
      (show 4*len k+1+len k+m ≤ 6*len k by omega)
    linarith only [h₁,hu,hk',show 0 ≤ k*len k by positivity]

#print axioms sliding
#print axioms all_scale
#print axioms all_blocks
end GN53.Packets.Chen
