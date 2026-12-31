import Strong
import Almost
namespace GN53.Slots

theorem strong_double (e : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ, 2200 ≤ K ∧ ∀ k ≥ K,
      ((misses k (slots k) (Centered k)).card:ℝ) * ((k:ℝ)+1)^e ≤ C * (2:ℝ)^k := by
  obtain ⟨C,hC,K,hK,h⟩ := transfer_double e
  exact ⟨C,hC,K,hK,fun k hk => h k hk _ _ (strong_selects (hK.trans hk))⟩

#print axioms strong_double
end GN53.Slots
