import Row11
import Apply
namespace GN53.Packets.Fresh
open Finset Filter Chen
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

def Split (n u : ℕ) := ∃ r s : ℕ,
  r.Prime ∧ s.Prime ∧ r<s ∧ n≤r^8 ∧ n-u=r*s

lemma shape {k n u : ℕ} (hu : u∈keep k n) (h : order n u=2) : Split n u := by
  obtain ⟨_,_,hq,hd,hr⟩ := mem_filter.mp (mem_filter.mp hu).1
  have hs : (n-u).primeFactorsList.Pairwise (· ≤ ·) :=
    (Nat.primeFactorsList_sorted _).pairwise
  have he := Nat.prod_primeFactorsList (show n-u ≠ 0 by omega)
  unfold order at h
  unfold fac at hd hr
  have hpair : ∃ r s : ℕ, (n-u).primeFactorsList=[r,s] := by
    generalize (n-u).primeFactorsList = xs at h ⊢
    rcases xs with _|⟨r, _|⟨s, _|⟨v,ys⟩⟩⟩ <;> simp at h ⊢
  obtain ⟨r,s,he'⟩ := hpair
  have hp : r.Prime := Nat.prime_of_mem_primeFactorsList (n:=n-u) (by rw [he'];simp)
  have hp' : s.Prime := Nat.prime_of_mem_primeFactorsList (n:=n-u) (by rw [he'];simp)
  rw [he'] at hs hd hr he
  simp at hs hd he
  exact ⟨r,s,hp,hp',by omega,hr r (by simp),he.symm⟩

lemma first {k n : ℕ} {A : Finset ℕ} (hn : 2^k ≤ n)
    (h : Row k n 1 A) : target k n := by
  obtain ⟨p,hp,_,hg⟩ := h.2 A Subset.rfl (by omega)
  refine ⟨p,?_,hg _ hn⟩
  intro i hi
  obtain ⟨hm,hl,hu,ho⟩ := h.1 _ (hp _ hi)
  obtain ⟨_,hp,hq,_⟩ := mem_filter.mp (mem_filter.mp hm).1
  exact ⟨hl,hu,hp,(exact_one hq).mp ho⟩

theorem pointwise_two :
    ∃ K : ℕ, 30000 ≤ K ∧ ∀ k≥K, ∀ n : ℕ, 2^k≤n → n<2*2^k → Even n →
      ∃ t : ℕ, ∃ A : Finset ℕ, 1≤t ∧ t≤2 ∧ n ≤ (k+1)^7*A.card ∧ Row k n t A := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp GN53.ChenGrid.fixed_window
  refine ⟨max 30000 K,le_max_left _ _,?_⟩
  intro k hk n hn hu he
  exact dense_row (by omega) hn hu (hK k (by omega) n hn hu he).1

theorem forced_semiprimes :
    ∃ K : ℕ, 30000 ≤ K ∧ ∀ k≥K, ∀ n : ℕ, 2^k≤n → n<2*2^k → Even n →
      target k n ∨ ∃ A : Finset ℕ, n ≤ (k+1)^7*A.card ∧
        (∀ u∈A, 5≤u ∧ u<2^k/2 ∧ u.Prime ∧ Split n u) ∧
        ∀ B : Finset ℕ, B⊆A → A.card≤2*B.card →
          ∃ p : ℕ → ℕ, (∀ i<k/3,p i∈B) ∧ Mutual p (k/3) n ∧ ∀ r≥2^k, FullGap k r p := by
  obtain ⟨K,h,hK⟩ := pointwise_two
  refine ⟨K,h,?_⟩
  intro k hk n hn hu he
  obtain ⟨t,A,h₁,h₂,hc,hr⟩ := hK k hk n hn hu he
  rcases show t=1 ∨ t=2 by omega with rfl | rfl
  · exact Or.inl (first hn hr)
  refine Or.inr ⟨A,hc,?_,hr.2⟩
  intro u hu
  obtain ⟨hm,hl,hu,ho⟩ := hr.1 _ hu
  exact ⟨hl,hu,(mem_filter.mp (mem_filter.mp hm).1).2.1,shape hm ho⟩

#print axioms shape
#print axioms first
#print axioms pointwise_two
#print axioms forced_semiprimes
end
end GN53.Packets.Fresh
