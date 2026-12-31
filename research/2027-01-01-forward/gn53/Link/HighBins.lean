import HighAssemble
namespace GN53.Slots.High
open Finset Radial Packets
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

def Buckets (A X : Finset ℕ) (B : ℕ → Finset ℕ) (k m H h r : ℕ) : Prop :=
  ∀ b ∈ X, (B b).Nonempty ∧ B b ⊆ A ∧
    (∀ x ∈ B b, x%(m*3^H) = b) ∧
    (∀ x ∈ B b, ∀ y ∈ B b, 2*((r+1)*Nat.dist x y) ≤ len k) ∧
    (4*h+1)^r * energy (B b) h < (((B b).card/5).choose h)^2

theorem from_bins {k m H h l r : ℕ} {A X : Finset ℕ} {B : ℕ → Finset ℕ}
    (hk : 2200 ≤ k) (hm : k ≤ m) (hu : l+(r+1) ≤ k)
    (hs : InBand k A) (hc : m*(3^(l+2)-1) < X.card)
    (hcop : m.Coprime 3) (hb : Buckets A X B k m H h r) :
    Unified k (l+(r+1)) m A := by
  have hex (b : ℕ) (hi : b ∈ X) : ∃ x, x ∈ B b := (hb b hi).1
  choose! a ha using hex
  have hmap : ∀ b ∈ X, a b%m ∈ range m := fun b _ => mem_range.mpr (Nat.mod_lt _ (by omega))
  obtain ⟨v,_,hv⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (n:=3^(l+2)-1) hmap (by rw [card_range]; exact hc)
  let T := X.filter fun b => a b%m = v
  change 3^(l+2)-1 < T.card at hv
  have hT : T ⊆ X := filter_subset _ _
  have he (b : ℕ) (hi : b ∈ T) : a b%(m*3^H) = b :=
    (hb b (hT hi)).2.2.1 _ (ha b (hT hi))
  have hi : Set.InjOn a (T : Set ℕ) := by
    intro x hx y hy heq
    exact (he x hx).symm.trans ((congrArg (fun z => z % (m*3^H)) heq).trans (he y hy))
  have hmod (b c : ℕ) (hx : b ∈ T) (hy : c ∈ T) : a c%m = a b%m :=
    (mem_filter.mp hy).2.trans (mem_filter.mp hx).2.symm
  apply assemble (H:=H) (h:=h) (Q:=T.image a) hk hm hu hs
  · rw [card_image_of_injOn hi]
    omega
  unfold Ready
  refine ⟨?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨b,hb',rfl⟩ := mem_image.mp hx
    exact (hb b (hT hb')).2.1 (ha b (hT hb'))
  · intro x hx y hy
    obtain ⟨b,hb',rfl⟩ := mem_image.mp hx
    obtain ⟨c,hc',rfl⟩ := mem_image.mp hy
    exact hmod b c hb' hc'
  · intro x hx y hy hd
    obtain ⟨b,hb',rfl⟩ := mem_image.mp hx
    obtain ⟨c,hc',rfl⟩ := mem_image.mp hy
    have h3 : a b ≡ a c [MOD 3^H] := by
      rw [← Int.natCast_modEq_iff,Int.modEq_iff_dvd]
      simpa only [Nat.cast_pow,Nat.cast_ofNat,shift] using hd
    have hm' : a b ≡ a c [MOD m] := hmod c b hc' hb'
    have hbc : a b%(m*3^H) = a c%(m*3^H) :=
      (Nat.modEq_and_modEq_iff_modEq_mul (hcop.pow_right H)).mp ⟨hm',h3⟩
    rw [he b hb',he c hc'] at hbc
    exact congrArg a hbc.symm
  · intro x hx
    obtain ⟨b,hb',rfl⟩ := mem_image.mp hx
    obtain ⟨_,hA,hres,hdis,hE⟩ := hb b (hT hb')
    refine ⟨B b,hA,rich_of_energy hE,?_⟩
    intro y hy
    have hmod' : a b ≡ y [MOD m*3^H] := (he b hb').trans (hres y hy).symm
    obtain ⟨hm',h3⟩ := (Nat.modEq_and_modEq_iff_modEq_mul (hcop.pow_right H)).mpr hmod'
    refine ⟨hm'.symm,?_,hdis _ (ha b (hT hb')) y hy⟩
    have h' := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr h3)
    simpa only [Nat.cast_pow,Nat.cast_ofNat,shift] using h'

#print axioms from_bins
end
end GN53.Slots.High
