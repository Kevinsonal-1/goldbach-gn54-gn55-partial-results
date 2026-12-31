import Bonus
import FromCover
namespace GN53.Slots
open Finset Packets Packets.Chen Packets.Slice Barycenter.BV Filter

theorem retained_bonus {k n : ℕ} (hk : 2200 ≤ k) (hh : 4000 ≤ height k)
    (hc : len k ≤ 128000*(k+1)^2*(keep k n).card) :
    Retained k n (boosted 4000 k) := by
  have ht := improved_count (R:=2) hk (by decide : 0 < 4000) hh (by decide) hc
  obtain ⟨hl,hu,_⟩ := sparse_units hk
  obtain ⟨hd,hd'⟩ := boosted_bounds hk (by decide : 0 < 4000) hh
  have := (sizes hk).1
  exact retained_of_count hk (by omega) hd' hl.le (by omega) ht

def HasInputs (k n : ℕ) : Prop :=
  ∃ (X Y : Data) (z t w : ℕ) (a b c L : ℝ) (T : Finset ℕ), Inputs k n X Y z t w a b c L T

theorem cover_bonus :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, n < 2*2^k → HasInputs k n →
      Retained k n (boosted 4000 k) := by
  filter_upwards [eventually_ge_atTop (2200:ℕ),high_enough 4000] with k hk hh n hu h
  obtain ⟨X,Y,z,t,w,a,b,c,L,T,hi⟩ := h
  exact retained_bonus hk hh (retain hk hu hi).2

#print axioms retained_bonus
#print axioms cover_bonus
end GN53.Slots
