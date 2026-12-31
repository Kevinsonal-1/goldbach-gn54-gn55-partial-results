import Energy12
import Scale12
namespace GN53.Arc
open Finset
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

lemma simple {k n : ℕ} (hk : 10000000≤k) (hn : 2^k≤n) (ht : ¬target k n) :
    (pairs k n).card ≤ 2^(11*k/20) := by
  have h₁ : k ≤ 2^(k/200) := by
    have := growth (a:=k/200) (by omega)
    omega
  have h₂ : 3^(k/3-2) ≤ 2^(8*(k/15+1)) := by
    rw [pow_mul]
    refine le_trans ?_ (Nat.pow_le_pow_left (by decide : 3^5 ≤ 2^8) (k/15+1))
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine (global_scarcity (by omega) hn ht).trans ((Nat.mul_le_mul
    (Nat.mul_le_mul (by decide : 194 ≤ 2^8) (Nat.pow_le_pow_left h₁ 3)) h₂).trans ?_)
  rw [←pow_mul,←pow_add,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem impact {k n : ℕ} {D : Finset ℕ} {U : ℕ → Finset ℕ}
    (hk : 10000000≤k) (hn : 2^k≤n) (ht : ¬target k n)
    (hd : ∀ d∈D,0<d ∧ d≤2^(k/2) ∧ Squarefree d)
    (hu : ∀ d∈D, U d ⊆ pairs k n) (hr : ∀ d∈D,∀ x∈U d,∀ y∈U d,x%d=y%d) :
    (k+1)*(∑ d∈D,W d*(U d).card) ≤ 2^(63*k/64) := by
  have ha (x : ℕ) (hx : x∈pairs k n) : x≤2^k := by
    have := mem_range.mp (mem_filter.mp hx).1
    omega
  have h₀ := ap_square ha (fun d h =>
    ⟨(hd d h).1,(hd d h).2.1.trans (Nat.pow_le_pow_right (by decide) (by omega)),(hd d h).2.2⟩) hu hr
  have h₁ : D.card ≤ 2^(k/2) := by
    have hh : D⊆Icc 1 (2^(k/2)) :=
      fun d h => mem_Icc.mpr ⟨(hd d h).1,(hd d h).2.1⟩
    simpa using card_le_card hh
  have h₂ := simple hk hn ht
  have h₃ : D.card+(pairs k n).card ≤ 2^(11*k/20+1) := by
    have hh : D.card ≤ 2^(11*k/20) :=
      h₁.trans (Nat.pow_le_pow_right (by decide) (by omega))
    rw [pow_succ];omega
  have h₄ : k+1 ≤ 2^(k/200) := by
    have := growth (a:=k/200) (by omega)
    omega
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (Nat.zero_le _)
  rw [mul_pow]
  refine (Nat.mul_le_mul (Nat.pow_le_pow_left h₄ 2) (h₀.trans (Nat.mul_le_mul
    (Nat.mul_le_mul_right (V k) h₁) (Nat.mul_le_mul h₂ (Nat.mul_le_mul_right (V k) h₃))))).trans ?_
  clear * - hk
  unfold V
  simp only [←pow_mul,←pow_add]
  apply Nat.pow_le_pow_right (by decide)
  linarith only [hk,Nat.div_mul_le_self k 200,Nat.div_mul_le_self k 2,Nat.div_mul_le_self k 6,
    Nat.div_mul_le_self (11*k) 20,Nat.lt_mul_div_succ (63*k) (by decide : 0<64)]

#print axioms simple
#print axioms impact
end GN53.Arc
