import HighBins
import Retained
namespace GN53.Slots.High
open Finset Packets Packets.Chen
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

def layer (k n j : ℕ) := (keep k n).filter fun x => (fac n x).length = j

theorem fixed_from_bins {k n m H h l r j : ℕ} {X : Finset ℕ} {B : ℕ → Finset ℕ}
    (hk : 2200 ≤ k) (hm : k ≤ m) (hu : l+(r+1) ≤ k)
    (hj : j ∈ Icc 1 2) (hc : m*(3^(l+2)-1) < X.card)
    (hcop : m.Coprime 3) (hb : Buckets (layer k n j) X B k m H h r) :
    Retained k n (l+(r+1)) := by
  have hA (x : ℕ) (hx : x ∈ layer k n j) :=
    mem_filter.mp (mem_filter.mp (mem_filter.mp hx).1).1
  have hs : InBand k (layer k n j) := by
    intro x hx
    obtain ⟨hl,hr⟩ := mem_Ioc.mp (hA _ hx).1
    exact ⟨hl,by omega⟩
  obtain ⟨_,_,p,hp,_,hg⟩ := from_bins hk hm hu hs hc hcop hb
  refine ⟨j,hj,p,?_,hg⟩
  intro i hi
  have hx := (hp i hi).1
  obtain ⟨h5,hN⟩ := bounds hk hs hx
  obtain ⟨hs,hpr,hq,hnd,hr⟩ := hA _ hx
  obtain ⟨hl,hu'⟩ := mem_Ioc.mp hs
  obtain ⟨hk',hj'⟩ := mem_filter.mp hx
  exact ⟨h5,hN,hl,hu',hpr,hq,hnd,hr,hj',or_iff_not_imp_left.mpr (split_keep hk')⟩

-- This only replaces the slot-selection step. The asymptotic estimate of
-- the number of qualifying buckets is an additional, separate input.
theorem bucket_certificate {k n m H h l r j : ℕ} {X : Finset ℕ} {B : ℕ → Finset ℕ}
    (hk : 2200 ≤ k) (hm : k ≤ m) (hu : l+(r+1) ≤ k)
    (hj : j ∈ Icc 1 2) (hc : m*(3^(l+2)-1) < X.card) (hcop : m.Coprime 3)
    (hb : ∀ b ∈ X, (B b).Nonempty ∧ B b ⊆ layer k n j ∧
      (∀ x ∈ B b, x%(m*3^H) = b) ∧
      (∀ x ∈ B b, ∀ y ∈ B b, 2*((r+1)*Nat.dist x y) ≤ len k) ∧
      energy (B b) h ≤ h*(B b).card^h ∧
      (4*h+1)^r * (h*(B b).card^h) < (((B b).card/5).choose h)^2) :
    Retained k n (l+(r+1)) := by
  apply fixed_from_bins (H:=H) (B:=B) (h:=h) hk hm hu hj hc hcop
  intro b hbx
  obtain ⟨hne,hs,hres,hdiam,he,ht⟩ := hb b hbx
  exact ⟨hne,hs,hres,hdiam,(Nat.mul_le_mul_left _ he).trans_lt ht⟩

#print axioms fixed_from_bins
#print axioms bucket_certificate
end
end GN53.Slots.High
