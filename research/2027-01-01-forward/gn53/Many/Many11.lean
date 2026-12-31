import Reserve11
namespace GN53.Packets.Fresh
open Finset Chen
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

def Across (k n m : ℕ) (p : ℕ → ℕ → ℕ) :=
  ∀ i < m,∀ j < m,i<j → ∀ a<k/3,∀ b<k/3,Nat.Coprime (n-p i a) (n-p j b)

lemma pack {k n t : ℕ} {A : Finset ℕ} (hk : 30000≤k) (hn : 2^k≤n)
    (h : Row k n t A) (hc : n≤(k+1)^7*A.card) (m : ℕ) (hm : m≤Rooms k+1) :
    ∃ p : ℕ → ℕ → ℕ, (∀ i < m, ∀ j<k/3,p i j∈A) ∧
      (∀ i < m, Mutual (p i) (k/3) n ∧ ∀ r≥2^k, FullGap k r (p i)) ∧ Across k n m p := by
  induction m with
  | zero =>
    exact ⟨fun _ _ => 0,fun i hi => by omega,fun i hi => by omega,fun i hi => by omega⟩
  | succ m ih =>
    obtain ⟨p,hp,hg,ha⟩ := ih (by omega)
    obtain ⟨u,hu,hmu,hgap,hcop⟩ := avoid hk hn h hc (by omega : m≤Rooms k) hp
    refine ⟨Function.update p m u,?_,?_,?_⟩
    · intro i hi
      by_cases e : i=m
      · simpa [e] using hu
      rw [Function.update_of_ne e]
      exact hp _ (by omega)
    · intro i hi
      by_cases e : i=m
      · rw [e,Function.update_self]
        exact ⟨hmu,hgap⟩
      rw [Function.update_of_ne e]
      exact hg _ (by omega)
    intro i hi j hj hij
    rw [Function.update_of_ne (show i≠m by omega)]
    by_cases e : j=m
    · rw [e,Function.update_self]
      exact hcop i (by omega)
    rw [Function.update_of_ne e]
    exact ha _ (by omega) _ (by omega) hij

theorem many_forced :
    ∃ K : ℕ, 30000≤K ∧ ∀ k≥K, ∀ n : ℕ, 2^k≤n → n<2*2^k → Even n →
      target k n ∨ ∃ p : ℕ → ℕ → ℕ,
        (∀ i<Rooms k+1, ∀ j<k/3, 4*len k < p i j ∧ p i j ≤ 5*len k ∧
          5≤p i j ∧ p i j<2^k/2 ∧ (p i j).Prime ∧ Split n (p i j)) ∧
        (∀ i<Rooms k+1, Mutual (p i) (k/3) n ∧ ∀ r≥2^k, FullGap k r (p i)) ∧
        Across k n (Rooms k+1) p := by
  obtain ⟨K,hK,hh⟩ := pointwise_two
  refine ⟨K,hK,?_⟩
  intro k hk n hn hu he
  obtain ⟨t,A,h₁,h₂,hc,h⟩ := hh k hk n hn hu he
  rcases show t=1 ∨ t=2 by omega with rfl | rfl
  · exact Or.inl (first hn h)
  obtain ⟨p,hp,hg,ha⟩ := pack (by omega) hn h hc _ le_rfl
  refine Or.inr ⟨p,?_,hg,ha⟩
  intro i hi j hj
  obtain ⟨hm,hl,hu,ho⟩ := h.1 _ (hp i hi j hj)
  obtain ⟨hiv,hpr,_⟩ := mem_filter.mp (mem_filter.mp hm).1
  exact ⟨(mem_Ioc.mp hiv).1,(mem_Ioc.mp hiv).2,hl,hu,hpr,shape hm ho⟩

#print axioms pack
#print axioms many_forced
end
end GN53.Packets.Fresh
