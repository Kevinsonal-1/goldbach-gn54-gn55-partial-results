import Wheel
namespace GN55
open Finset
noncomputable section

def pairs6 (S : Finset ℕ) (p q : ℕ) :=
  S.filter fun n => (3 ≤ n-p ∧ (n-p).Prime) ∧ (3 ≤ n-q ∧ (n-q).Prime)
def special6 (P : Finset ℕ) (p q : ℕ) := P.image (p+·) ∪ P.image (q+·)
def ordinary6 (S P : Finset ℕ) (p q : ℕ) := pairs6 S p q \ special6 P p q
def ex6 (S P : Finset ℕ) (p q : ℕ) := pairs6 S p q ∩ special6 P p q

theorem pair_number (S : Finset ℕ) (p q : ℕ) :
    pairDiff S p q 0 0 = ((pairs6 S p q).card:ℤ) := by
  rw [pairs6,← sum_boole]
  apply sum_congr rfl
  intro n _
  simp only [Nat.add_zero,prime3]
  split_ifs <;> simp_all

theorem comp_exception {l n p : ℕ} (hl : Nat.Prime l)
    (hc : 3 ≤ n-p ∧ (n-p).Prime) (hr : n%l=p%l) : n=p+l := by
  have he : p ≡ n [MOD l] := hr.symm
  have hd := (Nat.modEq_iff_dvd' (by have := hc.1; omega : p ≤ n)).mp he
  have hh := (hc.2.dvd_iff_eq hl.ne_one).mp hd
  omega

theorem ordinary_allowed {S P : Finset ℕ} {p q n : ℕ} (hp : ∀ l ∈ P, Nat.Prime l)
    (hn : n ∈ ordinary6 S P p q) (l : ℕ) (hl : l ∈ P) :
    n%l ∈ slots6 l p q := by
  obtain ⟨he,hne⟩ := mem_sdiff.mp hn
  obtain ⟨_,ha,hb⟩ := mem_filter.mp he
  refine mem_erase.mpr ⟨?_,mem_erase.mpr ⟨?_,mem_range.mpr (Nat.mod_lt n (hp l hl).pos)⟩⟩
  · intro h
    exact hne (mem_union.mpr (Or.inr (mem_image.mpr ⟨l,hl,(comp_exception (hp l hl) hb h).symm⟩)))
  · intro h
    exact hne (mem_union.mpr (Or.inl (mem_image.mpr ⟨l,hl,(comp_exception (hp l hl) ha h).symm⟩)))

theorem ex6_le (S P : Finset ℕ) (p q : ℕ) :
    (ex6 S P p q).card ≤ 2*P.card := by
  apply le_trans (card_le_card (show ex6 S P p q ⊆ special6 P p q from inter_subset_right))
  unfold special6
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

theorem split_pairs (S P : Finset ℕ) (p q : ℕ) :
    (pairs6 S p q).card = (ordinary6 S P p q).card + (ex6 S P p q).card :=
  (card_sdiff_add_card_inter _ _).symm

theorem wheel_sieve {S P : Finset ℕ} {a b : ℕ}
    (hp : ∀ l ∈ P, Nat.Prime l) (hs : ∀ n ∈ S, a ≤ n ∧ n < a+b*wheel6 P)
    (p q : ℕ) :
    pairDiff S p q 0 0 ≤ ((b * ∏ l ∈ P, free6 l p q : ℕ):ℤ) + (ex6 S P p q).card := by
  have h0 : (ordinary6 S P p q).card ≤ b * ∏ l ∈ P, free6 l p q :=
    wheel_count hp (fun n hn => hs n (mem_filter.mp (mem_sdiff.mp hn).1).1)
      (fun _ hn => ordinary_allowed hp hn)
  rw [pair_number,split_pairs S P,Nat.cast_add]
  exact add_le_add_left (by exact_mod_cast h0) _

theorem fixed_residue {S P : Finset ℕ} {p q l r : ℕ}
    (hp : ∀ u ∈ P, Nat.Prime u) (hl : l ∈ P) (hs : ∀ n ∈ S, n%l=r)
    (hbad : r=p%l ∨ r=q%l) :
    pairDiff S p q 0 0 = ((ex6 S P p q).card:ℤ) ∧ pairDiff S p q 0 0 ≤ 1 := by
  have ha (n : ℕ) (hn : n ∈ pairs6 S p q) : n=p+l ∨ n=q+l := by
    obtain ⟨h,h₁,h₂⟩ := mem_filter.mp hn
    exact hbad.imp (fun he => comp_exception (hp l hl) h₁ ((hs _ h).trans he))
      (fun he => comp_exception (hp l hl) h₂ ((hs _ h).trans he))
  have he : ex6 S P p q = pairs6 S p q := by
    refine inter_eq_left.mpr ?_
    intro n hn
    exact mem_union.mpr ((ha n hn).imp (fun h => mem_image.mpr ⟨l,hl,h.symm⟩)
      (fun h => mem_image.mpr ⟨l,hl,h.symm⟩))
  rw [pair_number,he]
  refine ⟨rfl,?_⟩
  have hh : (pairs6 S p q).card ≤ 1 := by
    apply card_le_one.mpr
    intro n hn m hm
    obtain ⟨hsn,hn₁,hn₂⟩ := mem_filter.mp hn
    obtain ⟨hsm,hm₁,hm₂⟩ := mem_filter.mp hm
    rcases hbad with h|h
    · exact (comp_exception (hp l hl) hn₁ ((hs _ hsn).trans h)).trans
        (comp_exception (hp l hl) hm₁ ((hs _ hsm).trans h)).symm
    · exact (comp_exception (hp l hl) hn₂ ((hs _ hsn).trans h)).trans
        (comp_exception (hp l hl) hm₂ ((hs _ hsm).trans h)).symm
  exact_mod_cast hh
end
end GN55
#print axioms GN55.comp_exception
#print axioms GN55.wheel_sieve
#print axioms GN55.fixed_residue

