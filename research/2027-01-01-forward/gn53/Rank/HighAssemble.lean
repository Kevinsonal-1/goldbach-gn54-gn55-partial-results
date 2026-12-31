import HighJoin
namespace GN53.Slots.High
open Finset Radial Packets
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

def Ready (A Q : Finset ℕ) (k m H h r : ℕ) : Prop :=
  Q ⊆ A ∧ (∀ a ∈ Q, ∀ x ∈ Q, x%m = a%m) ∧
  (∀ a ∈ Q, ∀ x ∈ Q, (3:ℤ)^H ∣ shift a x → x = a) ∧
  ∀ a ∈ Q, ∃ B ⊆ A, Rich B h r ∧
    ∀ x ∈ B, x%m = a%m ∧ (3:ℤ)^H ∣ shift a x ∧
      2*((r+1)*Nat.dist a x) ≤ len k

theorem assemble {k m H h l r : ℕ} {A Q : Finset ℕ}
    (hk : 2200 ≤ k) (hm : k ≤ m) (hu : l+(r+1) ≤ k)
    (hs : InBand k A) (hc : 3^(l+2) ≤ Q.card)
    (hr : Ready A Q k m H h r) :
    Unified k (l+(r+1)) m A := by
  obtain ⟨hQ,hmod,hinj,hb⟩ := hr
  have hD : 0 < len k := by have := (sizes hk).1; omega
  obtain ⟨a,ha,hw⟩ := anchor (D:=len k) (fun x hx => hs x (hQ hx)) hc
  obtain ⟨p,v,hp,hv,hsp⟩ := grow hD hw l (by omega)
  have hvl (i : ℕ) (hi : i < l) : v i < H := by
    by_contra! h
    obtain ⟨hx,hh,hne⟩ := hp i hi
    have he := hinj a ha _ hx ((pow_dvd_pow (3:ℤ) h).trans hh)
    apply hne
    simp [shift,he]
  obtain ⟨B,hB,hR,hh⟩ := hb a ha
  obtain ⟨q,hq,hf⟩ := independent hR a (r+1) le_rfl
  have hf' := concat_free (p:=p) (q:=q) (a:=a)
    (fun i hi => (hp i hi).2) hvl hv (fun i hi => (hh _ (hq i hi)).2.1) hf
  have ht : ∀ i < l+(r+1), concat p q l i ∈ A ∧ concat p q l i%m = a%m := by
    intro i hi
    unfold concat
    split
    · rename_i h
      exact ⟨hQ (hp i h).1,hmod a ha _ (hp i h).1⟩
    · have hx := hq (i-l) (by omega)
      exact ⟨hB hx,(hh _ hx).1⟩
  have hsq : 2*(∑ i ∈ range (r+1), Nat.dist a (q i)) ≤ len k := by
    apply le_of_mul_le_mul_left _ (show 0 < r+1 by omega)
    rw [mul_left_comm, mul_sum, mul_sum]
    exact (sum_le_sum (g:=fun _ => len k)
      (fun i hi => (hh _ (hq i (mem_range.mp hi))).2.2)).trans (by simp)
  have hsum : (∑ i ∈ range (l+(r+1)), Nat.dist a (concat p q l i)) < len k := by
    rw [concat_sum p q l (r+1) (fun _ x => Nat.dist a x)]
    rw [show l+2-l=2 by omega] at hsp
    omega
  exact ⟨a,hQ ha,_,ht,hsum,modulus_gap hm hk hu (hs _ (hQ ha)).1
    (fun i hi => (hs _ (ht i hi).1).2) (fun i hi => (ht i hi).2) hsum (free_affine hf')⟩

#print axioms assemble
end
end GN53.Slots.High
