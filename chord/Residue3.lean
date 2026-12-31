import Collision
set_option autoImplicit false
namespace Chord
open Finset

lemma prime_not_three {p : ℕ} (hp : p.Prime) (h : p ≠ 3) : ¬3 ∣ p := by
  intro hd
  exact h ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd).symm

theorem exceptional_quad {d n p h : ℕ} {G J : Finset ℕ}
    (hn : ¬3 ∣ n) (hh : ¬3 ∣ h) (hpos : 0 < h) (hp : p ∈ quads d n G J h) :
    p = 3 ∨ p = n-3-h := by
  obtain ⟨hp1,hp2,ha,hb,hc,hd⟩ := quad_factors hp
  by_contra! he
  have h1 := prime_not_three ha he.1
  have h2 := prime_not_three hb (by omega)
  have h3 := prime_not_three hc (by omega)
  have h4 := prime_not_three hd (by omega)
  omega

theorem exceptional_quad_bound {d n h : ℕ} (G J : Finset ℕ)
    (hn : ¬3 ∣ n) (hh : ¬3 ∣ h) (hpos : 0 < h) : (quads d n G J h).card ≤ 2 := by
  have hs : quads d n G J h ⊆ {3,n-3-h} := by
    intro p hp
    simpa only [mem_insert,mem_singleton] using exceptional_quad hn hh hpos hp
  apply le_trans (card_le_card hs)
  rw [card_insert_eq_ite,card_singleton]
  split <;> omega

theorem exceptional_empty {d n h : ℕ} (G J : Finset ℕ)
    (hn : ¬3 ∣ n) (hh : ¬3 ∣ h) (hpos : 0 < h)
    (hne : ¬(n-3).Prime) : quads d n G J h = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨h1,h2,_,hb,hc,_⟩ := quad_factors hp
  rcases exceptional_quad hn hh hpos hp with rfl|he
  · exact hne hc
  · rw [show p+h=n-3 by omega] at hb
    exact hne hb
#print axioms exceptional_quad_bound
#print axioms exceptional_empty
end Chord
