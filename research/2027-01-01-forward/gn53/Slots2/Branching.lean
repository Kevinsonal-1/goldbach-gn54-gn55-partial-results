import Core9
/- Ternary branching adapted from Core9.branch and Core9.tree. We keep
   one anchor with a fresh valuation outside every small set of labels. -/
namespace GN53.Slots
open Finset Packets Radial
open scoped Classical
set_option maxHeartbeats 1300000

lemma split_level {A : Finset ℕ} (ha : 1 < A.card) :
    ∃ j : ℕ, (∀ x ∈ A, ∀ y ∈ A, x % (3^j) = y % (3^j)) ∧
      ∃ x ∈ A, ∃ y ∈ A, x % (3^j*3) ≠ y % (3^j*3) := by
  classical
  let P := fun j : ℕ => ∃ x ∈ A, ∃ y ∈ A, x % (3^j) ≠ y % (3^j)
  have hp : ∃ j, P j := by
    obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp ha
    have h : x+y < 3^(x+y) := Nat.lt_pow_self (by decide)
    refine ⟨x+y,x,hx,y,hy,?_⟩
    rwa [Nat.mod_eq_of_lt (show x < 3^(x+y) by omega),
         Nat.mod_eq_of_lt (show y < 3^(x+y) by omega)]
  have h := Nat.find_spec hp
  have h0 : Nat.find hp ≠ 0 := by
    intro he
    rw [he] at h
    obtain ⟨x,_,y,_,hne⟩ := h
    rw [pow_zero] at hne
    omega
  let j := Nat.find hp - 1
  refine ⟨j, ?_, ?_⟩
  · intro x hx y hy
    by_contra hn
    exact Nat.find_min hp (show j < Nat.find hp by unfold j; omega) ⟨x,hx,y,hy,hn⟩
  · rw [← pow_succ, show j+1 = Nat.find hp by unfold j; omega]
    exact h

def Fresh (A : Finset ℕ) (a t : ℕ) : Prop :=
  ∀ S : Finset ℕ, S.card ≤ t → ∃ x ∈ A, ∃ j ∉ S, Level (shift a x) j

lemma higher {x a j : ℕ} : x % (3^j*3) = a % (3^j*3) ↔
    (3:ℤ)^(j+1) ∣ shift a x := by
  have he : ((3^j*3:ℕ):ℤ) = (3:ℤ)^(j+1) := by push_cast; rw [pow_succ]
  rw [←he]
  exact ⟨fun h => Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr h.symm),
    fun h => (Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr h)).symm⟩

lemma lift_fresh {A B : Finset ℕ} {a j t : ℕ} (hb : B ⊆ A)
    (hB : ∀ x ∈ B, (3:ℤ)^(j+1) ∣ shift a x)
    (ho : ∃ x ∈ A, Level (shift a x) j)
    (h : ∀ S : Finset ℕ, S.card < t → ∃ x ∈ B, ∃ l ∉ S, Level (shift a x) l) :
    Fresh A a t := by
  intro S hs
  by_cases hj : j ∈ S
  · obtain ⟨x,hx,l,hl,he⟩ := h (S.erase j) ((card_erase_lt_of_mem hj).trans_le hs)
    have hn : l ≠ j := by
      intro e
      subst l
      exact he.2 (hB x hx)
    exact ⟨x,hb hx,l,fun hm => hl (mem_erase.mpr ⟨hn,hm⟩),he⟩
  · obtain ⟨x,hx,he⟩ := ho
    exact ⟨x,hx,j,hj,he⟩

theorem branching (t : ℕ) (A : Finset ℕ) (ha : 3^t < A.card) :
    ∃ a ∈ A, Fresh A a t := by
  induction t using Nat.strong_induction_on generalizing A with
  | ind t ih =>
    obtain ⟨j,hall,x,hx,y,hy,hne⟩ := split_level
      (lt_of_le_of_lt (Nat.one_le_pow _ _ (by decide)) ha)
    let f := fun u : ℕ => u/(3^j)%3
    have hm : ∀ u ∈ A, f u ∈ range 3 := fun _ _ => mem_range.mpr (Nat.mod_lt _ (by decide))
    have aux : ∃ b a, a ∈ A.filter (fun u => f u = b) ∧
        ∀ S : Finset ℕ, S.card < t →
          ∃ v ∈ A.filter (fun u => f u = b), ∃ l ∉ S, Level (shift a v) l := by
      cases t with
      | zero => exact ⟨f x,x,mem_filter.mpr ⟨hx,rfl⟩,fun _ hs => False.elim (by omega)⟩
      | succ t =>
        obtain ⟨b,_,hb⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
          (n:=3^t) hm (by rw [card_range,mul_comm,←pow_succ]; exact ha)
        obtain ⟨a,h1,h2⟩ := ih t (by omega) _ hb
        exact ⟨b,a,h1,fun S hs => h2 S (by omega)⟩
    obtain ⟨b,a,ha',hs⟩ := aux
    obtain ⟨ha0,hfa⟩ := mem_filter.mp ha'
    refine ⟨a,ha0,lift_fresh (j:=j) (filter_subset _ _) ?_ ?_ hs⟩
    · intro u hu
      obtain ⟨hu,hfu⟩ := mem_filter.mp hu
      apply higher.mp
      rw [Nat.mod_mul,Nat.mod_mul (x:=a),hall _ hu _ ha0]
      change a % (3^j) + 3^j * f u = a % (3^j) + 3^j * f a
      rw [hfu,hfa]
    · have hout : ∃ u ∈ A, u % (3^j*3) ≠ a % (3^j*3) := by
        by_cases he : x % (3^j*3) = a % (3^j*3)
        · exact ⟨y,hy,fun h => hne (he.trans h.symm)⟩
        · exact ⟨x,hx,he⟩
      obtain ⟨u,hu,he⟩ := hout
      refine ⟨u,hu,?_,mt higher.mpr he⟩
      have hq : ((3^j:ℕ):ℤ) ∣ shift a u :=
        Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr (hall _ ha0 _ hu))
      simpa using hq

#print axioms branching
end GN53.Slots

