import Anchor
namespace GN53.Slots
open Finset Packets Radial
open scoped Classical
set_option maxHeartbeats 1600000

def Ray (Q : Finset ℕ) (D d a t : ℕ) : Prop :=
  ∃ p v : ℕ → ℕ, (∀ i < t, p i ∈ Q ∧ Level (shift a (p i)) (v i)) ∧
    (∀ i < t, ∀ j < t, v i = v j → i = j) ∧
    2^(d-t)*(∑ i ∈ range t, Nat.dist a (p i)) < 2*D

lemma grow {Q : Finset ℕ} {D d a : ℕ} (hD : 0 < D)
    (ha : ∀ t < d, ∀ S : Finset ℕ, S.card ≤ t →
      ∃ x ∈ Q, 2^(d-1-t)*Nat.dist a x ≤ D ∧ ∃ j ∉ S, Level (shift a x) j)
    (t : ℕ) (ht : t ≤ d) : Ray Q D d a t := by
  induction t with
  | zero => exact ⟨id,id,by simp,by simp,by simp [hD]⟩
  | succ t ih =>
    obtain ⟨p,v,hp,hv,hs⟩ := ih (by omega)
    obtain ⟨x,hx,hd,j,hj,hl⟩ := ha t ht ((range t).image v)
      (card_image_le.trans (by simp))
    have hn (i : ℕ) (hi : i < t) : v i ≠ j :=
      fun h => hj (mem_image.mpr ⟨i,mem_range.mpr hi,h⟩)
    refine ⟨Function.update p t x,Function.update v t j,?_,?_,?_⟩
    · intro i hi
      by_cases h : i=t
      · simpa [h] using (show x ∈ Q ∧ Level (shift a x) j from ⟨hx,hl⟩)
      · simpa [Function.update_of_ne h] using hp i (by omega)
    · intro i hi l hl'
      by_cases h : i=t
      · subst i
        by_cases h' : l=t
        · exact fun _ => h'.symm
        rw [Function.update_self,Function.update_of_ne h']
        exact fun he => False.elim (hn l (by omega) he.symm)
      rw [Function.update_of_ne h]
      by_cases h' : l=t
      · subst l
        rw [Function.update_self]
        exact fun he => False.elim (hn i (by omega) he)
      rw [Function.update_of_ne h']
      exact hv i (by omega) l (by omega)
    · rw [sum_range_succ,Function.update_self]
      have he : (∑ i ∈ range t, Nat.dist a (Function.update p t x i)) =
          ∑ i ∈ range t, Nat.dist a (p i) := by
        refine sum_congr rfl fun i hi => ?_
        rw [Function.update_of_ne (mem_range.mp hi).ne]
      rw [he,mul_add,show d-(t+1)=d-1-t by omega]
      rw [show d-t=d-1-t+1 by omega,pow_succ',mul_assoc] at hs
      omega

-- Generalization of Core9.first_level to an arbitrary permutation and skipped levels.
lemma unique_level {t : ℕ} {r c : ℕ → ℤ} {v : ℕ → ℕ}
    (hr : ∀ i < t, Level (r i) (v i))
    (hv : ∀ i < t, ∀ j < t, v i = v j → i = j)
    (hc : ∀ i < t, |c i| ≤ 2) (he : ∃ i < t, c i ≠ 0) :
    (∑ i ∈ range t, c i*r i) ≠ 0 := by
  obtain ⟨i,hi,hi'⟩ := he
  obtain ⟨j,hj,hmin⟩ := exists_min_image ((range t).filter fun i => c i ≠ 0) v
    ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,hi'⟩⟩
  obtain ⟨hj,hne⟩ := mem_filter.mp hj
  intro hz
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
  apply hne
  apply cancel3 (hr j (mem_range.mp hj)) (hc j (mem_range.mp hj))
  rw [show c j*r j = -(∑ i ∈ (range t).erase j, c i*r i) by omega]
  exact dvd_neg.mpr h

theorem cluster {Q : Finset ℕ} {D d : ℕ} (hD : 0 < D) (hd : 1 ≤ d)
    (hq : ∀ x ∈ Q, 4*D < x ∧ x ≤ 5*D+1)
    (hc : 3^d ≤ Q.card) :
    ∃ a ∈ Q, ∃ p : ℕ → ℕ, (∀ i < d, p i ∈ Q) ∧
      (∑ i ∈ range d, Nat.dist a (p i)) < D ∧ Affine p d := by
  obtain ⟨a,ha,hh⟩ := anchor hq hc
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  obtain ⟨p,v,hp,hv,hs⟩ := grow hD hh t (by omega)
  let q := Function.update p t a
  have hq' (i : ℕ) (hi : i < t) : q i = p i := Function.update_of_ne hi.ne _ _
  have hqa : q t = a := Function.update_self _ _ _
  refine ⟨a,ha,q,?_,?_,?_⟩
  · intro i hi
    by_cases h : i=t
    · rwa [h,hqa]
    · rw [hq' i (by omega)]
      exact (hp i (by omega)).1
  · rw [sum_range_succ,hqa,Nat.dist_self,add_zero]
    have he : (∑ i ∈ range t, Nat.dist a (q i)) = ∑ i ∈ range t, Nat.dist a (p i) := by
      refine sum_congr rfl fun i hi => ?_
      rw [hq' i (mem_range.mp hi)]
    rw [he]
    rw [show t.succ-t=1 by omega,pow_one] at hs
    omega
  intro c hcoef hsum hw
  have hz : (∑ i ∈ range (t+1), c i * shift a (q i)) = 0 := by
    simp only [shift,mul_sub,sum_sub_distrib,←sum_mul,hsum,hw,zero_mul,sub_zero]
  rw [sum_range_succ,hqa,show shift a a = 0 by simp [shift],mul_zero,add_zero] at hz
  have hzero (i : ℕ) (hi : i < t) : c i = 0 := by
    by_contra hne
    refine unique_level (r:=fun l => shift a (q l)) (v:=v) ?_ hv
      (fun j hj => hcoef j (by omega)) ⟨i,hi,hne⟩ hz
    intro j hj
    rw [hq' j hj]
    exact (hp j hj).2
  rw [sum_range_succ,sum_eq_zero (fun i hi => hzero i (mem_range.mp hi))] at hsum
  intro i hi
  by_cases he : i=t
  · subst i; simpa using hsum
  exact hzero i (by omega)
#print axioms cluster
end GN53.Slots

