import Prune
namespace GN53.Slots
open Finset Packets Radial
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

variable {k j n z a : ℕ} {Q : Finset ℕ}

lemma level_mod (a x j : ℕ) :
    x%3^j = a%3^j ↔ (3:ℤ)^j ∣ shift a x := by
  rw [show (3:ℤ)^j = ((3^j:ℕ):ℤ) by simp]
  exact ⟨fun h => Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr h.symm),
    fun h => (Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr h)).symm⟩

lemma room_level {x y : ℕ} (hl : Level (shift a x) j) (hy : y ∈ room Q k j x) :
    Level (shift a y) j := by
  have h : y % 3^(j+1) = x % 3^(j+1) := congrArg Prod.snd (mem_filter.mp hy).2
  have hd := pow_dvd_pow 3 (Nat.le_succ j)
  have ht : y % 3^j = x % 3^j := by
    rw [← Nat.mod_mod_of_dvd y hd,h,Nat.mod_mod_of_dvd x hd]
  exact ⟨(level_mod _ _ _).mp (ht.trans ((level_mod _ _ _).mpr hl.1)),
    fun he => hl.2 ((level_mod _ _ _).mp (h.symm.trans ((level_mod _ _ _).mpr he)))⟩

lemma replace_one {x : ℕ} {T : Finset ℕ}
    (hz : 3≤z) (clean : ∀ y∈Q, Fresh.clean n z y)
    (hl : Level (shift a x) j) (hT : T ⊆ Q) (hc : T.card ≤ k)
    (ht : ∀ u∈T, u%3^(j+1) = a%3^(j+1))
    (hh : 2*k*n < (room Q k j x).card*(3^j*z)) :
    ∃ y ∈ room Q k j x, ∀ u∈T, Nat.Coprime (n-u) (n-y) := by
  let B := Q.filter fun v => v%3^j=a%3^j
  have hb : ∀ y∈B, Fresh.clean n z y := fun _ hy => clean _ (mem_filter.mp hy).1
  have hs : Fresh.Same B (3^j) :=
    fun _ hu _ hv => (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm
  let bad := fun u => (B.erase u).filter fun v => ¬Nat.Coprime (n-u) (n-v)
  have hc' : ∀ u ∈ T, (bad u).card*(3^j*z) ≤ 2*n := by
    intro u hu
    have hv := pow_dvd_pow 3 (Nat.le_succ j)
    have hm : u % 3^j = a % 3^j := by
      rw [←Nat.mod_mod_of_dvd u hv,ht u hu,Nat.mod_mod_of_dvd a hv]
    exact Fresh.blocked hz hb hs (mem_filter.mpr ⟨hT hu,hm⟩) ⟨j,rfl⟩
  by_contra! hx
  have hsub : room Q k j x ⊆ T.biUnion bad := by
    intro y hy
    obtain ⟨u,hu,hbad⟩ := hx y hy
    have hyle := room_level hl hy
    have hne : y ≠ u := fun h => hyle.2 ((level_mod _ _ _).mp (by rw [h]; exact ht u hu))
    exact mem_biUnion.mpr ⟨u,hu,mem_filter.mpr ⟨mem_erase.mpr ⟨hne,
      mem_filter.mpr ⟨(mem_filter.mp hy).1,(level_mod _ _ _).mpr hyle.1⟩⟩,hbad⟩⟩
  have h₁ := Nat.mul_le_mul_right (3^j*z) ((card_le_card hsub).trans card_biUnion_le)
  rw [sum_mul] at h₁
  have h₂ := h₁.trans (sum_le_sum hc')
  rw [sum_const,smul_eq_mul] at h₂
  linarith only [hh,h₂,Nat.mul_le_mul_right n hc]

#print axioms replace_one
end
end GN53.Slots

