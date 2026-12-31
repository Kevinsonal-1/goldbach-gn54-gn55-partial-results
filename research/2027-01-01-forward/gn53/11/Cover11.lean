import Fold11
import Budget11
import Alternatives11

namespace GN53.Packets.Slice
open Finset Real Barycenter.BV Chen
open Barycenter.BV.Dynamic.Cut (Range full middle_cost)
open Three.Labels
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

/-- Explicit interfaces for the original sequence X and the weighted switched sequence Y.
    No bound for the sifted cardinalities themselves is assumed. -/
structure Inputs (k n : ℕ) (X Y : Data) (z t w : ℕ) (a b c L : ℝ) (T : Finset ℕ) : Prop where
  startX : Range X z w a
  startY : Range Y t w c
  ha : 1 < a
  xlevel : 3999/1000*log a ≤ log X.D
  ylevel : 2999/1000*log c ≤ log Y.D
  large : 100000 ≤ log a
  size : log b = Barycenter.BV.Dynamic.Cut.B*log a
  bpos : 0<b
  hab : a≤b
  ht : ∀ i∈T,z < i
  lo : ∀ i∈T,a ≤ (i:ℝ)
  hi : ∀ i∈T,(i:ℝ) ≤ b
  valid : Barycenter.BV.Valid X T
  localRate : ∀ i∈T,rate X i ≤ (100001/100000)*(1/(i:ℝ))
  unit : 0 < L
  main : (len k:ℝ)*L ≤ 128*((k:ℝ)+1)^2*mass0 X z
  compare : mass0 Y t ≤ 492/1000*mass0 X z
  errX : 10000*remain X (z.primesLE ∪ T) 1 ≤ mass0 X z
  errY : 10000*remain Y t.primesLE 1 ≤ mass0 X z
  initial : (∑ i∈stock X z,X.f i) ≤ L*(sift k n).card + mass0 X z/10000
  first : L*(total k n:ℝ) ≤ (∑ i∈T,onRoot X z i) + mass0 X z/10000
  second : L*((switched k n True).card + 2*((switched k n False).card:ℝ)) ≤
    (∑ i∈stock Y t,Y.f i) + mass0 X z/10000

variable {k n : ℕ} {X Y : Data} {z t w : ℕ} {a b c L : ℝ} {T : Finset ℕ}

theorem retain (hk : 2200 ≤ k) (hu : n < 2*2^k) (h : Inputs k n X Y z t w a b c L T) :
    mass0 X z ≤ 1000*L*(keep k n).card ∧
      len k ≤ 128000*(k+1)^2*(keep k n).card := by
  have hx := full h.startX h.ha h.xlevel
  have hm := middle_cost h.startX h.ha h.xlevel h.large h.size h.bpos h.hab T
    h.ht h.lo h.hi h.valid h.localRate
  have hy := Barycenter.BV.Dynamic.Cut.switched h.startY h.ylevel
  have h₀ := remain_mono X h.startX.ready (show z.primesLE ⊆ z.primesLE ∪ T from subset_union_left) 1
  have hh := counts hk hu
  unfold loss at hh
  have hh' : 2*((sift k n).card:ℝ) ≤ total k n + ((switched k n True).card:ℝ) +
      2*((switched k n False).card:ℝ) + 2*((keep k n).card:ℝ) := by exact_mod_cast hh
  have hs : 0 ≤ mass0 X z := positive X h.startX.ready h.startX.good.1 1
  have h₁ : mass0 X z ≤ 1000*L*(keep k n).card := by
    linarith only [hx,hm,hy,h₀,hs,h.errX,h.errY,h.compare,h.initial,h.first,h.second,
      mul_le_mul_of_nonneg_left hh' h.unit.le]
  refine ⟨h₁,?_⟩
  have ht : (len k:ℝ) ≤ 128000*((k:ℝ)+1)^2*(keep k n).card := by
    apply le_of_mul_le_mul_right _ h.unit
    linarith only [h.main,mul_le_mul_of_nonneg_left h₁ (sq_nonneg ((k:ℝ)+1))]
  exact_mod_cast ht

theorem no_triples (hk : 30000 ≤ k) (hn : 2^k ≤ n) (hu : n < 2*2^k)
    (h : Inputs k n X Y z t w a b c L T) :
    target k n ∨ ProductGroup k n := by
  have hsize := (retain (by omega) hu h).2
  have hs : (Three.sieveLevel k)^8 < n := by
    unfold Three.sieveLevel
    rw [←pow_mul]
    exact lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide : 1<2) (by omega)) hn
  have hav (p : ℕ) (hp : p∈keep k n) : Three.Labels.Valid k n p ∧ tag k n p=0 := by
    obtain ⟨hi,ht⟩ := mem_filter.mp hp
    obtain ⟨h₀,h₁,h₂,_,h₃⟩ := mem_filter.mp hi
    obtain ⟨hl,hr⟩ := mem_Ioc.mp h₀
    unfold fac at ht
    refine ⟨⟨hl,hr,h₁,h₂,?_,by omega⟩,?_⟩
    · intro l hpr hle hd
      exact (lt_of_le_of_lt (Nat.pow_le_pow_left hle 8) hs).not_ge
        (h₃ l ((Nat.mem_primeFactorsList (by omega)).mpr ⟨hpr,hd⟩))
    unfold tag
    generalize (n-p).primeFactorsList = xs at *
    rcases xs with _|⟨r,_|⟨s,_|⟨u,ys⟩⟩⟩
    · rfl
    · rfl
    · rfl
    simp at ht
  apply zeros (A:=keep k n) hk hn hu (fun _ hp => (hav _ hp).1)
  refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
  have he : pile k n (keep k n) 0 = keep k n := filter_true_of_mem (fun p hp => (hav p hp).2)
  rw [he]
  by_contra! hh
  have hg : 2001 ≤ Three.Labels.cap k := by
    unfold Three.Labels.cap
    exact le_trans (by decide : 2001 ≤ 2^11) (Nat.pow_le_pow_right (by decide) (by omega))
  have ht : 0 < (k+1)^3*limit k := by unfold limit;positivity
  linarith only [hsize,room hk,Nat.mul_le_mul_left ((k+1)^2) hh,
    Nat.mul_le_mul_right ((k+1)^3*limit k) hg,ht]

#print axioms retain
#print axioms no_triples
end
end GN53.Packets.Slice
