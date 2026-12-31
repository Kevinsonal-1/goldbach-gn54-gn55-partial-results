import Advance12
import Step12
namespace GN53.Arc
open Finset
open scoped Classical
set_option maxHeartbeats 2200000

noncomputable def hits (k n H x : ℕ) := (Icc H (3*H)).filter (fun h => Good k n H h x)

lemma popular {k n H B x : ℕ} (hk : 20≤k) (hp : 0<H)
    (hn : 16*k^2*H≤n) (hu : n≤B*H) (hx : Fast n B H x) :
    H ≤ (hits k n H x).card * (2*B+1) := by
  have h₀ : 0<n := lt_of_lt_of_le (by positivity) hn
  have h₁ : 0<B := Nat.pos_of_mul_pos_right (h₀.trans_le hu)
  have hm : 8*k*H+H≤n := by
    have : 8*k+1 ≤ 16*k^2 := by nlinarith
    linarith only [Nat.mul_le_mul_right H this,hn]
  obtain ⟨a,b,δ,ha,hd,hs,he⟩ := hx
  let T := (H:ℤ)/δ*a
  let w := fun i:ℕ => ((H+H/2+i:ℕ):ℤ)
  have step (i : ℕ) (hi : i∈range H) :
      ∃ h ∈ hits k n H x, ∃ j∈range (2*B+1), (h:ℤ)=w i+j*T := by
    obtain ⟨j,hj,h₃,h₄,h₅⟩ := advance (n:=(n:ℤ)) (by omega) (by exact_mod_cast hu)
      (by omega) ha hd hs he ((8*k*H:ℕ):ℤ) (by positivity) (by exact_mod_cast hm) (w i)
    have hw := mem_range.mp hi
    rw [mul_assoc j] at h₄ h₅
    let z := w i+j*T
    have hz : (H:ℤ) ≤ z ∧ z ≤ 3*(H:ℤ) := by
      change 2*|j*T|≤(H:ℤ) at h₄
      rw [abs_eq_max_neg] at h₄
      unfold z w;omega
    have hzz : (z.toNat:ℤ)=z := by omega
    refine ⟨z.toNat,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩,
      j.toNat,mem_range.mpr (by omega),?_⟩
    · change ((8*k*H:ℕ):ℤ)≤z*x%n ∧ z*x%n<((8*k*H:ℕ):ℤ)+H at h₅
      rw [←hzz] at h₅
      unfold Good
      exact_mod_cast h₅
    rw [hzz,Int.toNat_of_nonneg hj]
  choose! h hh j hj heq using step
  rw [←card_range (2*B+1),←card_product]
  apply le_trans (card_range H).ge
  apply card_le_card_of_injOn (fun i => (h i,j i))
  · exact fun i hi => mem_product.mpr ⟨hh _ hi,hj _ hi⟩
  intro u hu v hv e
  obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
  have h₆ := heq _ hu
  rw [e₁,e₂,heq _ hv] at h₆
  unfold w at h₆
  omega

#print axioms popular
end GN53.Arc
