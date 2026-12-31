import Retained
import Cover11
namespace GN53.Slots
open Finset Packets Packets.Chen Packets.Slice Barycenter.BV
variable {k n : ℕ} {X Y : Data} {z t w : ℕ} {a b c L : ℝ} {T : Finset ℕ}

-- Conditional on the full explicit Inputs of Cover11.
theorem from_cover (hk : 2200 ≤ k) (hu : n < 2*2^k)
    (h : Inputs k n X Y z t w a b c L T) : Retained k n (baseTwo k) :=
  retained_base hk (retain hk hu h).2

#print axioms from_cover
end GN53.Slots
