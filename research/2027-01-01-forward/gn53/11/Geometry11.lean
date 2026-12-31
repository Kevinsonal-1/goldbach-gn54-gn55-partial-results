import Labels11
-- Adapted from the local tenth/Fans10.lean scale and offset arguments.
namespace GN53.Packets.Three.Labels
open Finset Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

lemma room {k : ℕ} (hk : 30000 ≤ k) :
    128*(k+1)^3*(cap k*limit k) ≤ len k := by
  have h₁ : k+1 ≤ 2^(k/100) := by
    have := growth (a:=k/100) (by omega)
    omega
  have h₂ : 3^(k/3-2) ≤ 2^(8*(k/15+1)) := by
    rw [pow_mul]
    refine le_trans ?_ (Nat.pow_le_pow_left (by decide : 3^5 ≤ 2^8) (k/15+1))
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h₃ : (sieveLevel k)^22 ≤ len k :=
    Barycenter.BV.Dynamic.Rich.near (by unfold sieveLevel; exact Nat.one_le_pow _ _ (by decide))
      (large_scale hk).1
  unfold cap limit
  refine le_trans (Nat.mul_le_mul
    (Nat.mul_le_mul (show 128 ≤ 2^7 by decide) (Nat.pow_le_pow_left h₁ 3))
    (Nat.mul_le_mul (le_refl (2^(2*k/5))) (Nat.mul_le_mul ((Nat.le_succ k).trans h₁) h₂))) ?_
  refine le_trans ?_ h₃
  unfold sieveLevel
  simp only [←pow_mul,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

def Bundle (k n : ℕ) (P : Finset ℕ) : Prop :=
  ∃ p : ℕ → ℕ, (∀ j<k/3, p j ∈ P ∧ 5 ≤ p j ∧ p j < 2^k/2 ∧ Valid k n (p j)) ∧
    ∀ r≥2^k, FullGap k r p

lemma bundle {k n : ℕ} {P : Finset ℕ} (hk : 30000 ≤ k) (hp : ∀ p∈P, Valid k n p)
    (hc : (k+1)*limit k < P.card) : Bundle k n P := by
  have h₀ : k+1 ≤ len k := by
    have h := (width_info (show 2200 ≤ k by omega)).1
    have := (arithmetic (show 2200 ≤ k by omega)).2.1
    have : width k ≤ lower k := Nat.div_le_self _ _
    omega
  have h₁ : len k < (k+1)*wide k := Nat.lt_mul_div_succ _ (by omega)
  have h₂ : (k+1)*wide k ≤ 2*len k := by
    have := Nat.mul_div_le (len k) (k+1)
    unfold wide
    rw [mul_add,mul_one]
    omega
  have hw : 0 < wide k := Nat.succ_pos _
  have hmap : ∀ p∈P, offset k p ∈ range (k+1) := by
    intro p ht
    obtain ⟨hl,hu,_⟩ := hp _ ht
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hw).mpr (by omega))
  obtain ⟨i,hi,hcard⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (n:=limit k) hmap (by rw [card_range];exact hc)
  have hi' : i < k+1 := mem_range.mp hi
  let L := 4*len k+i*wide k
  have hsmall : L+wide k ≤ 6*len k := by
    have := Nat.mul_le_mul_right (wide k) (show i+1 ≤ k+1 by omega)
    rw [add_mul,one_mul] at this
    unfold L; omega
  have htop := (arithmetic (show 2200 ≤ k by omega)).2.2
  have h₃ := Nat.mul_le_mul_right (wide k) (show 2*(k/3) ≤ k+1 by omega)
  have h₄ := Nat.mul_le_mul (show 2*(k/3) ≤ k+1 by omega) hsmall
  have h₅ := Nat.le_mul_of_pos_left (len k) (show 0 < k+1 by omega)
  have hf : 2*(k/3)*wide k+k ≤ L ∧ k+2*(k/3)*(L+wide k) ≤ 2^k :=
    ⟨by unfold L; omega,by linarith only [h₄,h₅,htop,h₀]⟩
  have span (p : ℕ) (hm : p ∈ P.filter fun p => offset k p = i) : L ≤ p ∧ p < L+wide k := by
    obtain ⟨ht,he⟩ := mem_filter.mp hm
    obtain ⟨hl,hu,_⟩ := hp _ ht
    unfold offset at he
    have h₆ := Nat.div_mul_le_self (p-4*len k) (wide k)
    have h₇ := Nat.lt_mul_div_succ (p-4*len k) hw
    rw [he] at h₆ h₇
    rw [mul_add,mul_one,mul_comm (wide k)] at h₇
    unfold L
    omega
  obtain ⟨p,hp',hgap⟩ := wide_gap (by omega : 2200 ≤ k) hf span hcard
  refine ⟨p,?_,hgap⟩
  intro j hj
  have hm := (mem_filter.mp (hp' _ hj)).1
  have hv := hp _ hm
  obtain ⟨hl,hu,_⟩ := hv
  have h₈ := Nat.le_mul_of_pos_left (len k) (by omega : 0 < k+1)
  refine ⟨hm,by omega,?_,hp _ hm⟩
  linarith only [hu,htop,h₀,h₈, Nat.div_add_mod (2^k) 2, Nat.mod_lt (2^k) (by decide : 0<2)]
#print axioms room
#print axioms bundle
end
end GN53.Packets.Three.Labels
