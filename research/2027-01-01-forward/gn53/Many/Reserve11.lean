import Point11
namespace GN53.Packets.Fresh
open Finset Filter Chen
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
variable {k n t : ℕ} {A : Finset ℕ}

def Rooms (k : ℕ) := 2^(k/9) / (6*(k/3)*(k+1)^7)

lemma share (hn : 2^k≤n) (hk : 30000≤k)
    (h : Row k n t A) {p : ℕ} (hp : p∈A) :
    (A.filter fun u => ¬Nat.Coprime (n-p) (n-u)).card * 2^(k/9) ≤ 3*n := by
  have hz : 3≤(2:ℕ)^(k/9) :=
    (by decide : 3≤2^2).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have ha (u : ℕ) (hu : u∈A) := (keeps hn (h.1 _ hu).1).2.2.2
  have hh := blocked hz ha (q:=1) (by unfold Same;intro u _ v _;omega) hp ⟨0,rfl⟩
  let S := (A.erase p).filter fun u => ¬Nat.Coprime (n-p) (n-u)
  have hs : (A.filter fun u => ¬Nat.Coprime (n-p) (n-u)) ⊆ insert p S := by
    intro u hu
    obtain ⟨hm,hne⟩ := mem_filter.mp hu
    by_cases he : u=p
    · exact mem_insert.mpr (Or.inl he)
    exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_erase.mpr ⟨he,hm⟩,hne⟩))
  have hc := (card_le_card hs).trans (card_insert_le _ _)
  refine (Nat.mul_le_mul_right _ hc).trans ?_
  rw [one_mul] at hh
  have he : 2^(k/9)≤n := (Nat.pow_le_pow_right (by decide) (Nat.div_le_self k 9)).trans hn
  unfold S
  linarith only [hh,he]

theorem avoid {m : ℕ} {p : ℕ → ℕ → ℕ}
    (hk : 30000≤k) (hn : 2^k≤n) (h : Row k n t A) (hc : n≤(k+1)^7*A.card)
    (hm : m≤Rooms k) (hp : ∀ i < m, ∀ j<k/3,p i j∈A) :
    ∃ u : ℕ → ℕ, (∀ j<k/3,u j∈A) ∧ Mutual u (k/3) n ∧
      (∀ r≥2^k, FullGap k r u) ∧ ∀ i < m,∀ j<k/3,∀ l<k/3,Nat.Coprime (n-p i j) (n-u l) := by
  let J := (range m) ×ˢ (range (k/3))
  let S := fun a : ℕ×ℕ => A.filter fun u => ¬Nat.Coprime (n-p a.1 a.2) (n-u)
  let F := J.biUnion S
  have hc' : F.card * 2^(k/9) ≤ m*(k/3)*(3*n) := by
    refine (Nat.mul_le_mul_right _ (show F.card ≤ ∑ a∈J,(S a).card from card_biUnion_le)).trans ?_
    rw [sum_mul]
    refine (sum_le_sum (g:=fun _ => 3*n) ?_).trans_eq (by simp [J])
    intro a ha
    obtain ⟨hi,hj⟩ := mem_product.mp ha
    exact share hn hk h (hp _ (mem_range.mp hi) _ (mem_range.mp hj))
  have h₀ : m*(6*(k/3)*(k+1)^7) ≤ 2^(k/9) :=
    (Nat.le_div_iff_mul_le (by have : 0<k/3 := (by omega); positivity)).mp hm
  have hf : 2*F.card ≤ A.card := by
    apply le_of_mul_le_mul_right _ (show 0<2^(k/9) by positivity)
    linarith only [Nat.mul_le_mul_right A.card h₀,hc',Nat.mul_le_mul_left (6*m*(k/3)) hc]
  have he : A.card ≤ 2*(A \ F).card := by
    have : A ⊆ (A \ F) ∪ F := fun a ha => by
      by_cases h : a∈F
      · exact mem_union_right _ h
      exact mem_union_left _ (mem_sdiff.mpr ⟨ha,h⟩)
    have hh := (card_le_card this).trans (card_union_le _ _)
    omega
  obtain ⟨u,hu,hmut,hgap⟩ := h.2 _ sdiff_subset he
  refine ⟨u,fun j hj => (mem_sdiff.mp (hu _ hj)).1,hmut,hgap,?_⟩
  intro i hi j hj l hl
  obtain ⟨ha,hne⟩ := mem_sdiff.mp (hu l hl)
  by_contra hno
  exact hne (mem_biUnion.mpr ⟨(i,j),mem_product.mpr ⟨mem_range.mpr hi,
    mem_range.mpr hj⟩,mem_filter.mpr ⟨ha,hno⟩⟩)

#print axioms share
#print axioms avoid
end
end GN53.Packets.Fresh
