import Switch11
namespace GN53.Packets.Slice
open Finset Chen
open scoped Classical
noncomputable section

/-- These are explicit analytic inputs, deliberately separate from the combinatorics. -/
def Estimates (k n : ℕ) (B : ℝ) : Prop :=
  (len k : ℝ) ≤ ((k:ℝ)+1)^2*B ∧
  878*B ≤ 100*(sift k n).card ∧
  100*(total k n:ℝ) ≤ 1149*B ∧
  100*((switched k n True).card:ℝ) ≤ 469*B ∧
  200*((switched k n False).card:ℝ) ≤ 58*B

lemma budget {k n : ℕ} {B : ℝ} (hk : 2200 ≤ k) (hu : n < 2*2^k)
    (h : Estimates k n B) :
    2*B ≤ 5*(keep k n).card ∧ 2*len k ≤ 5*(k+1)^2*(keep k n).card := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := h
  have ht := counts hk hu
  unfold loss at ht
  have hr : 2*((sift k n).card:ℝ) ≤ total k n + ((switched k n True).card:ℝ) +
      2*((switched k n False).card:ℝ) + 2*((keep k n).card:ℝ) := by exact_mod_cast ht
  have hg : 2*B ≤ 5*(keep k n).card := by linarith
  have ht' : 2*(len k:ℝ) ≤ 5*((k:ℝ)+1)^2*(keep k n).card := by
    linarith only [h₀,mul_le_mul_of_nonneg_left hg (sq_nonneg ((k:ℝ)+1))]
  exact ⟨hg,by exact_mod_cast ht'⟩

theorem two_or_prime {k n : ℕ} {B : ℝ} (hk : 2200 ≤ k) (hn : 2^k ≤ n)
    (hu : n < 2*2^k) (h : Estimates k n B) :
    Batch k (keep k n) ∧
    (target k n ∨ (3*len k ≤ 8*(k+1)^2*(products k n).card ∧ Batch k (products k n))) := by
  have hc := (budget hk hu h).2
  have hp : 0 < len k := by
    have hd := (arithmetic hk).2.1
    have hl : 0 < lower k := by unfold lower; positivity
    omega
  have h₀ := overhead hk
  constructor
  · refine pack hk (Subset.refl _) ?_
    by_contra! hh
    linarith only [Nat.mul_le_mul_left ((k+1)^2) hh,h₀,hp,hc]
  by_cases hf : target k n
  · exact Or.inl hf
  have hs : keep k n ⊆ exacts k n ∪ products k n := by
    intro p hp
    by_cases h : (n-p).Prime
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,h⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hp,split_keep hp h⟩)
  have h₁ := (card_le_card hs).trans (card_union_le _ _)
  have h₂ := le_of_not_gt (fun h => hf (prime_case hk hn h))
  have h₃ := Nat.mul_le_mul_left ((k+1)^2) (h₁.trans (Nat.add_le_add_right h₂ _))
  have h₄ : 3*len k ≤ 8*(k+1)^2*(products k n).card := by linarith only [h₀,h₃,hc]
  refine Or.inr ⟨h₄,pack hk (show products k n ⊆ keep k n from filter_subset _ _) ?_⟩
  by_contra! hh
  linarith only [Nat.mul_le_mul_left ((k+1)^2) hh,h₀,hp,h₄]

#print axioms budget
#print axioms two_or_prime
end
end GN53.Packets.Slice
