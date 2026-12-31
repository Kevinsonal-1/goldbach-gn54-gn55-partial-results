import Mathlib
open Finset
namespace SharedWheel

/-- X contains the odd prime labels of non-isolated tree vertices, not their ranks.
The map t assigns the tree ID of a label. A subset of factors may be used. -/
def struck (n p : ℕ) (X : Finset ℕ) : Finset ℕ :=
  X.filter fun a => a % p = n % p

theorem per_factor {n p w L A : ℕ} {X R : Finset ℕ} (t : ℕ → ℕ)
    (hc : Nat.Coprime w p) (hb : ∀ a ∈ X, L ≤ a ∧ a ≤ A)
    (hr : ∀ a ∈ X, a % w ∈ R) :
    ((struck n p X).image t).card ≤ R.card * ((A-L)/(w*p)+1) := by
  let f := fun a : ℕ => (a%w, (a-L)/(w*p))
  have hi : Set.InjOn f (↑(struck n p X) : Set ℕ) := by
    intro a ha b hb' he
    obtain ⟨ha1,ha2⟩ := mem_filter.mp ha
    obtain ⟨hb1,hb2⟩ := mem_filter.mp hb'
    have he1 : a % w = b % w := congrArg Prod.fst he
    have he2 : (a-L)/(w*p) = (b-L)/(w*p) := congrArg Prod.snd he
    have h : a ≡ b [MOD w*p] := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
      ⟨he1,ha2.trans hb2.symm⟩
    have haL := (hb a ha1).1
    have hbL := (hb b hb1).1
    have := (Nat.modEq_iff_eq_of_div_eq he2).mp (Nat.ModEq.sub_right haL hbL h)
    omega
  have hs : (struck n p X).image f ⊆ R ×ˢ range ((A-L)/(w*p)+1) := by
    intro y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    have hX := (mem_filter.mp ha).1
    exact mem_product.mpr ⟨hr a hX,mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (Nat.sub_le_sub_right (hb a hX).2 L)))⟩
  have h := card_le_card hs
  rw [card_image_of_injOn hi,card_product,card_range] at h
  exact card_image_le.trans h

def covered (n : ℕ) (t : ℕ → ℕ) (X P : Finset ℕ) :=
  P.biUnion fun p => (struck n p X).image t

/-- Exempt labels are charged once globally. Only newly covered trees are charged. -/
theorem union_bound {n w L A : ℕ} {X R P : Finset ℕ} (t : ℕ → ℕ)
    (E B : Finset ℕ)
    (hc : ∀ p ∈ P, Nat.Coprime w p)
    (hb : ∀ a ∈ X, a ∉ E → t a ∉ B → L ≤ a ∧ a ≤ A)
    (hr : ∀ a ∈ X, a ∉ E → t a ∉ B → a % w ∈ R) :
    (covered n t X P \ B).card ≤ ((E ∩ X).image t \ B).card +
      ∑ p ∈ P, R.card * ((A-L)/(w*p)+1) := by
  let Y := X.filter fun a => a ∉ E ∧ t a ∉ B
  have sub : covered n t X P \ B ⊆ ((E ∩ X).image t \ B) ∪ covered n t Y P := by
    intro v hv
    obtain ⟨h,hB⟩ := mem_sdiff.mp hv
    obtain ⟨p,hp,ht⟩ := mem_biUnion.mp h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
    obtain ⟨hX,he⟩ := mem_filter.mp ha
    by_cases hx : a ∈ E
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_image_of_mem t (mem_inter.mpr ⟨hx,hX⟩),hB⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨p,hp,mem_image_of_mem t
        (mem_filter.mpr ⟨mem_filter.mpr ⟨hX,hx,hB⟩,he⟩)⟩)
  refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  refine card_biUnion_le.trans (sum_le_sum fun p hp =>
    per_factor (n:=n) t (hc p hp) ?_ ?_)
  · intro a ha
    obtain ⟨hx,he,hB⟩ := mem_filter.mp ha
    exact hb a hx he hB
  · intro a ha
    obtain ⟨hx,he,hB⟩ := mem_filter.mp ha
    exact hr a hx he hB

theorem six {n A : ℕ} {X P : Finset ℕ} (t : ℕ → ℕ) (B : Finset ℕ)
    (hn : n%3 ≠ 0) (hc : ∀ p ∈ P, Nat.Coprime 6 p)
    (hX : ∀ a ∈ X, 3 ≤ a ∧ a ≤ A ∧ a.Prime ∧ a%2 = 1 ∧ a%3 ≠ n%3) :
    (covered n t X P \ B).card ≤ ((({3} : Finset ℕ) ∩ X).image t \ B).card +
      ∑ p ∈ P, ((A-5)/(6*p)+1) := by
  let R : Finset ℕ := {if n%3 = 1 then 5 else 1}
  have h (a : ℕ) (ha : a ∈ X) (he : a ∉ ({3} : Finset ℕ)) :
      5 ≤ a ∧ a ≤ A ∧ a%6 ∈ R := by
    obtain ⟨h3,hA,hp,ho,hr⟩ := hX a ha
    simp only [mem_singleton] at he
    have hd : a%3 ≠ 0 := by
      intro hz
      rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hz) with h | h <;> omega
    simp only [R,mem_singleton]
    split <;> omega
  have hu := union_bound (n:=n) (R:=R) (A:=A) (L:=5) (X:=X) t {3} B hc
    (fun a ha he _ => ⟨(h a ha he).1,(h a ha he).2.1⟩) (fun a ha he _ => (h a ha he).2.2)
  simpa only [R,card_singleton,one_mul] using hu
#print axioms union_bound
#print axioms six
end SharedWheel
