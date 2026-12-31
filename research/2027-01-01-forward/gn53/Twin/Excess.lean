import Hinge
open Finset Filter Real GN53.Packets GN53.Packets.Chen GN53.Packets.Slice
open GN53.Packets.Slice.Front GN53.ChenGrid Barycenter.BV
open Barycenter.BV.Dynamic.Cut (full middle_cost)
open scoped Classical
noncomputable section
namespace GN53.ChenProbe
set_option maxHeartbeats 2000000

lemma allowance {k n z t w : ℕ} {X Y : Data} {a b c L : ℝ} {T : Finset ℕ}
    (hk : 30000 ≤ k) (hn : 2^k ≤ n) (hu : n < 2*2^k)
    (h : Inputs k n X Y z t w a b c L T) :
    2547/1000*mass0 X z ≤ L*(H k n + 4*((exacts k n).card:ℝ)) := by
  have hx := full h.startX h.ha h.xlevel
  have hm := middle_cost h.startX h.ha h.xlevel h.large h.size h.bpos h.hab T
    h.ht h.lo h.hi h.valid h.localRate
  have h₀ := remain_mono X h.startX.ready (show z.primesLE ⊆ z.primesLE ∪ T from subset_union_left) 1
  have hh : 4*((sift k n).card:ℝ) ≤ total k n + (H k n:ℝ) + 4*((exacts k n).card:ℝ) :=
    by exact_mod_cast count_bound (by omega : 2200 ≤ k) hn hu
  linarith only [hx,hm,h₀,h.errX,h.initial,h.first,mul_le_mul_of_nonneg_left hh h.unit.le]

lemma strict {k n z t w : ℕ} {X Y : Data} {a b c L : ℝ} {T : Finset ℕ}
    (hk : 30000 ≤ k) (hn : 2^k ≤ n) (hu : n < 2*2^k)
    (h : Inputs k n X Y z t w a b c L T) (hf : ¬ GN53.target k n) :
    2546/1000*mass0 X z < L*H k n := by
  have hp : (exacts k n).card ≤ k*limit k := le_of_not_gt (fun hh =>
    hf (coarse (by omega) hn hh))
  have hg : 2 ≤ mult k := Nat.le_self_pow (by omega : 9*k/20 ≠ 0) 2
  have h₁ : 128000*(k+1)^2*(4*(exacts k n).card) < len k := by
    have hh := Nat.mul_le_mul hg (Nat.mul_le_mul_left 2 hp)
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (by linarith only [hh] :
      4*(exacts k n).card ≤ mult k*(2*k*limit k))) (large_room hk)
  have h₂ : 128000*((k:ℝ)+1)^2*(4*((exacts k n).card:ℝ)) < len k := by exact_mod_cast h₁
  have h₃ : 4000*L*(exacts k n).card < mass0 X z := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 128*((k:ℝ)+1)^2 by positivity)
    linarith only [mul_lt_mul_of_pos_right h₂ h.unit,h.main]
  linarith only [allowance hk hn hu h,h₃]

theorem excess :
    ∀ᶠ k : ℕ in atTop, ∀ n z : ℕ, 2^k ≤ n → n < 2*2^k → Even n →
    (∀ l : ℕ, l ≤ z ↔ l^8<n) → ¬ GN53.target k n →
    2546/1000*main k n z < log n*H k n := by
  obtain ⟨w,hh⟩ := assembled_inputs
  filter_upwards [hh,comparison_complete,eventually_ge_atTop (30000:ℕ)] with
    k h hc hk n z hn hu he hz hf
  obtain ⟨t,ht⟩ := sixth (show 1≤n by have h := Nat.lt_two_pow_self (n:=k); omega)
  exact strict hk hn hu (h n z t hn hu he hz ht (hc n z t hn hu he hz ht)) hf

theorem upper_implies_target :
    ∀ᶠ k : ℕ in atTop, ∀ n z : ℕ, 2^k ≤ n → n < 2*2^k → Even n →
    (∀ l : ℕ, l ≤ z ↔ l^8<n) → log n*H k n ≤ 2546/1000*main k n z →
    GN53.target k n := by
  filter_upwards [excess] with k h n z hn hu he hz hh
  exact Classical.byContradiction fun hf => hh.not_gt (h n z hn hu he hz hf)

#print axioms allowance
#print axioms strict
#print axioms excess
#print axioms upper_implies_target
end GN53.ChenProbe

