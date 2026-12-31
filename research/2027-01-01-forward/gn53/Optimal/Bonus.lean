import Units
import Wheel
namespace GN53.Slots
open Finset Packets Filter
set_option maxHeartbeats 1400000

def bonus (g k : ℕ) := Nat.log 3 (height k / g)
def boosted (g k : ℕ) := slots k + bonus g k

theorem high_enough (u : ℕ) : ∀ᶠ k : ℕ in atTop, u ≤ height k := by
  filter_upwards [eventually_ge_atTop ((2:ℕ)^(2^(2*u)))] with k hk
  have h := Nat.le_log_of_pow_le (by decide : 1 < 2)
    (Nat.le_log_of_pow_le (by decide : 1 < 2) hk)
  unfold height
  omega

theorem bonus_unbounded (g : ℕ) (hg : 0 < g) : Tendsto (bonus g) atTop atTop := by
  refine tendsto_atTop.2 ?_
  intro u
  filter_upwards [high_enough (3^u*g)] with k hk
  exact Nat.le_log_of_pow_le (by decide) ((Nat.le_div_iff_mul_le hg).mpr hk)

lemma bonus_cost {k g : ℕ} (hg : 0 < g) (hh : g ≤ height k) :
    3^(bonus g k) * g ≤ height k := by
  exact (Nat.le_div_iff_mul_le hg).mp
    (Nat.pow_log_le_self 3 (Nat.div_pos hh hg).ne')

theorem boosted_bounds {k g : ℕ} (hk : 2200 ≤ k) (hg : 0 < g) (hh : g ≤ height k) :
    2 ≤ boosted g k ∧ boosted g k ≤ k := by
  have ht := bonus_cost hg hh
  obtain ⟨hlo,_,hcap,_⟩ := slots_bounds hk
  refine ⟨by unfold boosted; omega,?_⟩
  have hheight : height k ≤ k :=
    (Nat.div_le_self _ _).trans (Nat.log_le_self _ _ |>.trans (Nat.log_le_self _ _))
  have hf : k ≤ factor k := by
    unfold factor
    calc
      _ ≤ (k+1)^1 := by simp
      _ ≤ (k+1)^4 := Nat.pow_le_pow_right (by omega) (by decide)
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by decide)
  have hx : 3^(bonus g k) ≤ factor k :=
    ((Nat.le_mul_of_pos_right _ hg).trans ht).trans (hheight.trans hf)
  have h : 3^(boosted g k) ≤ 3^k := by
    unfold boosted
    rw [pow_add]
    exact ((Nat.mul_le_mul_left _ hx).trans hcap).trans (Nat.pow_le_pow_left (by decide) _)
  exact le_of_not_gt (fun h' => h.not_gt (Nat.pow_lt_pow_right (by decide) h'))

-- R accounts for the number of layers and B for the supply constant.
theorem improved_count {k g B R c : ℕ} (hk : 2200 ≤ k) (hg : 0 < g)
    (hh : g ≤ height k) (hr : R*B ≤ 64*g)
    (hc : len k ≤ B*(k+1)^2*c) :
    R*((modulus k).totient*(3^(boosted g k)-1)) < c := by
  have ht := bonus_cost hg hh
  have hu := (sparse_units hk).2.2
  have hcz : (modulus k).totient * 3^(bonus g k) * g ≤ 4*k := by
    rw [mul_assoc,mul_comm]
    exact (Nat.mul_le_mul_right _ ht).trans hu
  have hm : R*B*((modulus k).totient*3^(bonus g k)) ≤ 256*k := by
    have hv := Nat.mul_le_mul_right ((modulus k).totient*3^(bonus g k)) hr
    linarith only [hv,hcz]
  have hn := ((slots_bounds hk).2.2.1.trans (sizes hk).2.2).trans (Nat.mul_le_mul_left _ hc)
  by_contra! h
  have hc' := h.trans (Nat.mul_le_mul_left R (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
  have hh' := hn.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc'))
  unfold factor boosted at hh'
  rw [pow_add] at hh'
  have hb := Nat.mul_le_mul_left (64*(k+1)^3*3^(slots k)) hm
  have hp : 0 < 3^(slots k)*(k+1)^3 := by positivity
  linarith only [hh',hb,hp]

theorem improved_pool {k g B : ℕ} {A : Finset ℕ} (hk : 2200 ≤ k) (hg : 0 < g)
    (hh : g ≤ height k) (hB : B ≤ 64*g) (hc : len k ≤ B*(k+1)^2*A.card)
    (hb : InBand k A) (hp : ∀ x ∈ A, Nat.Prime x) :
    Unified k (boosted g k) (modulus k) A := by
  have h := improved_count (R:=1) hk hg hh (by simpa using hB) hc
  rw [one_mul] at h
  obtain ⟨hl,hu,_⟩ := sparse_units hk
  obtain ⟨hd,hd'⟩ := boosted_bounds hk hg hh
  have := (sizes hk).1
  exact units_select hk (by omega) hd' hl.le (by omega) hb hp h

#print axioms bonus_unbounded
#print axioms improved_count
#print axioms improved_pool
end GN53.Slots
