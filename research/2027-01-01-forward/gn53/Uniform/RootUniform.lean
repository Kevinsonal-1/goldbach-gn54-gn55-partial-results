import RootTags
import RootLoss
import OffsetCode
import HighFixed
/- Explicit root count and uniform integer budget for the second-term
   offset certificate. No input from a prime-tuple conjecture. -/
namespace GN53.Slots.Energy
open Finset Real Packets Packets.Chen
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
variable {Q : Finset ℕ} {k n b D t R Y : ℕ}

def bound (k D R Y t : ℕ) : ℕ :=
  ⌊(4/3:ℝ)*D * (72*log k / log ((Y:ℝ)+1))^(2*t) + (R:ℝ)^4⌋₊

theorem uniform_sieve
    (hq : ∀ y∈Q, eligible n y) (hd : D<n) (hn : n < 2*2^k)
    (hk : 4≤k) (ht : 4*t≤k) (hsize : 2*(k+1+(2*t)^2*(k+2)) ≤ k^2)
    (hy : 1≤Y) (hyb : Y<b) (hyn : Y^8<n) (hr : 1<R)
    (hcut : 8*((2*t:ℕ):ℝ)*log Y ≤ log R) :
    High.Uniform Q b D t (bound k D R Y t) := by
  intro U hc _ hu
  have hu' (u : ℕ) (h : u∈U) := (hu _ h).trans_lt hd
  let T := tags n U
  let P := Y.primesLE \ (range (k+1) ∪ badPrimes T)
  have hp : P ⊆ Y.primesLE := sdiff_subset
  have hT : ∀ x∈T, x≤2^(k+2) := by
    intro x hx
    rw [pow_add]
    rcases mem_union.mp hx with h|h
    · obtain ⟨u,_,rfl⟩ := mem_image.mp h
      omega
    obtain ⟨u,_,rfl⟩ := mem_image.mp h
    omega
  have hbad := bad_bound hT
  have he : T.card=2*t := (tags_card hu').trans (by rw [hc])
  rw [he] at hbad
  have hlo : 2*(Y.primesLE \ P).card ≤ k^2 := by
    have hs : Y.primesLE \ P ⊆ range (k+1) ∪ badPrimes T := by
      intro x hx
      obtain ⟨h1,h2⟩ := mem_sdiff.mp hx
      exact Classical.byContradiction fun h => h2 (mem_sdiff.mpr ⟨h1,h⟩)
    have hm := (card_le_card hs).trans (card_union_le _ _)
    rw [card_range] at hm
    omega
  have ha (p : ℕ) (i : p∈P) : (roots n b U p).card=2*t := by
    have hgood : p ∉ badPrimes T := fun h => (mem_sdiff.mp i).2 (mem_union_right _ h)
    exact (roots_count hu' (Nat.prime_of_mem_primesLE (hp i)) hgood b).trans (by rw [hc])
  have hs (p : ℕ) (i : p∈P) : 2*(2*t) ≤ p ∧ p<b ∧ p^8<n := by
    have hl : p ∉ range (k+1) := fun h => (mem_sdiff.mp i).2 (mem_union_left _ h)
    have hu := (Nat.mem_primesLE.mp (hp i)).1
    rw [mem_range] at hl
    exact ⟨by omega,by omega,(Nat.pow_le_pow_left hu 8).trans_lt hyn⟩
  exact Nat.le_floor (fixed_dimensional (D:=D) hq hp ha hs hy hr hcut hk hlo)

lemma eligible_keep {x : ℕ} (hx : x∈keep k n) : eligible n x := by
  obtain ⟨_,hpr,hgt,_,hf⟩ := mem_filter.mp (mem_filter.mp hx).1
  exact ⟨hpr,by omega,fun p hp hd => hf p
    ((Nat.mem_primeFactorsList (by omega : n-x≠0)).mpr ⟨hp,hd⟩)⟩

theorem layer_uniform (j : ℕ)
    (hd : len k<n) (hn : n < 2*2^k)
    (hk : 4≤k) (ht : 4*t≤k) (hsize : 2*(k+1+(2*t)^2*(k+2)) ≤ k^2)
    (hy : 1≤Y) (hyb : Y<4*len k+1) (hyn : Y^8<n) (hr : 1<R)
    (hcut : 8*((2*t:ℕ):ℝ)*log Y ≤ log R) :
    High.Uniform (High.layer k n j) (4*len k+1) (len k) t (bound k (len k) R Y t) :=
  uniform_sieve (fun _ h => eligible_keep (mem_filter.mp h).1) hd hn hk ht hsize
    hy hyb hyn hr hcut

#print axioms uniform_sieve
#print axioms eligible_keep
#print axioms layer_uniform
end
end GN53.Slots.Energy

