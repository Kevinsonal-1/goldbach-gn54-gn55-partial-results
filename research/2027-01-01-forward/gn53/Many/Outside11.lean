import Separate11
namespace GN53.Packets.Fresh
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
variable {n q z t : ℕ} {A B : Finset ℕ} {p : ℕ → ℕ}

lemma outside (hz : 3≤z) (ha : ∀ v∈A, clean n z v) (hs : Same A q)
    (hq : ∃ j:ℕ,q=3^j) (hb : B ⊆ A) (hp : ∀ i < t,p i∈B)
    (hh : 4*B.card ≤ 3*A.card) (hd : 8*t*n < A.card*(q*z)) :
    ∃ v∈A, v∉B ∧ ∀ i<t,Nat.Coprime (n-p i) (n-v) := by
  let bad := fun i => (A.erase (p i)).filter fun v => ¬Nat.Coprime (n-p i) (n-v)
  by_contra! h
  have sub : A \ B ⊆ (range t).biUnion bad := by
    intro v hv
    obtain ⟨ha',hb'⟩ := mem_sdiff.mp hv
    obtain ⟨i,hi,hh'⟩ := h v ha' hb'
    have hne : v ≠ p i := by rintro rfl;exact hb' (hp _ hi)
    exact mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem_filter.mpr
      ⟨mem_erase.mpr ⟨hne,ha'⟩,hh'⟩⟩
  have h₀ := Nat.mul_le_mul_right (q*z) ((card_le_card sub).trans card_biUnion_le)
  rw [sum_mul] at h₀
  have h₁ := h₀.trans (sum_le_sum (g:=fun _ => 2*n)
    (fun i hi => blocked hz ha hs (hb (hp i (mem_range.mp hi))) hq))
  rw [sum_const,smul_eq_mul,card_range] at h₁
  have h₂ : A.card ≤ 4*(A \ B).card := by rw [card_sdiff_of_subset hb];omega
  linarith only [Nat.mul_le_mul_right (q*z) h₂,h₁,hd]

lemma third (hq : 0<q) (hs : Same A q) (ha : 1<A.card) :
    ∃ B : Finset ℕ, B ⊆ A ∧ A.card≤3*B.card ∧ Same B (q*3) ∧
    ∀ v∈A, v∉B → ∀ x∈B, v%(q*3) ≠ x%(q*3) := by
  let f := fun u : ℕ => u/q%3
  have hm : ∀ u∈A,f u∈range 3 := fun _ _ => mem_range.mpr (Nat.mod_lt _ (by decide))
  obtain ⟨b,_,hb⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (n:=(A.card-1)/3) hm (by rw [card_range]; omega)
  refine ⟨A.filter (fun x => f x=b),filter_subset _ _,by omega,?_,?_⟩
  · intro v hv x hx
    obtain ⟨hv,h₁⟩ := mem_filter.mp hv
    obtain ⟨hx,h₂⟩ := mem_filter.mp hx
    rw [Nat.mod_mul,Nat.mod_mul (x:=x),hs v hv x hx]
    change x%q+q*f v=x%q+q*f x
    rw [h₁,h₂]
  intro v hv hne x hx he
  rw [Nat.mod_mul,Nat.mod_mul (x:=x),hs v hv x (mem_filter.mp hx).1] at he
  have hh : f v=f x := Nat.eq_of_mul_eq_mul_left hq (Nat.add_left_cancel he)
  exact hne (mem_filter.mpr ⟨hv,hh.trans (mem_filter.mp hx).2⟩)

#print axioms outside
#print axioms third
end
end GN53.Packets.Fresh
