import Depth
namespace GN53.Slots
open Finset Packets Radial
set_option maxHeartbeats 1300000
open scoped Classical

def InBand (k : ℕ) (A : Finset ℕ) : Prop :=
  ∀ p ∈ A, 4*len k < p ∧ p ≤ 5*len k+1

lemma bounds {k : ℕ} {A : Finset ℕ} (hk : 2200 ≤ k) (hs : InBand k A)
    {p : ℕ} (hp : p ∈ A) : 5 ≤ p ∧ p < 2^k/2 := by
  obtain ⟨h1,h2,_⟩ := sizes hk
  have h3 := Nat.mul_le_mul_right (len k) (show 16 ≤ 16*(k+1) by omega)
  have := hs p hp
  omega

-- The last step is adapted from Core9.span_gap, parameterized by d.
lemma close {k d : ℕ} {p : ℕ → ℕ} (hp : ∀ i < d, p i ≤ 2^k)
    (hb : k+2*(∑ i ∈ range d, Nat.dist 0 (p i)) ≤ 2^k)
    (hsep : ∀ c : ℕ → ℤ, (∀ i < d, |c i| ≤ 2) → (∃ i < d, c i ≠ 0) →
      (k:ℤ) ≤ |∑ i ∈ range d, c i * shift 0 (p i)|) : Universal k d p := by
  intro r hr
  apply bridge (lt_of_lt_of_le (by positivity) hr) (fun i hi => (hp i hi).trans hr)
  intro c hh he z
  by_cases hz : z=0
  · simpa [hz,shift] using hsep c hh he
  have hsmall := bound_sub (x:=0) (p:=p) (k:=k) (b:=2^k) (by omega) hh
  simp only [shift,Nat.cast_zero,sub_zero] at hsmall
  have hbig : (r:ℤ) ≤ |(r:ℤ)*z| := by
    rw [abs_mul,Nat.abs_cast]
    exact le_mul_of_one_le_right (by positivity) (by rw [abs_eq_max_neg]; omega)
  simp only [abs_eq_max_neg] at hsmall hbig ⊢
  omega

lemma mass {k : ℕ} {A : Finset ℕ} (hk : 2200 ≤ k)
    (ha : len k ≤ 150*(k+1)^2*A.card) :
    (k+1)*(k*3^(depth k-2)) < A.card := by
  obtain ⟨hd,_,ht,_⟩ := depth_bounds hk
  have hn := (sizes hk).2.2.trans (Nat.mul_le_mul_left _ ha)
  have hp := ht.trans hn
  have he : 3^(depth k-2) ≤ 3^depth k := Nat.pow_le_pow_right (by decide) (by omega)
  have hm := (Nat.mul_le_mul_right (denom k) he).trans hp
  by_contra! h
  have hh := hm.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h))
  unfold denom at hh
  have hh' : 0 < 3^(depth k-2)*(k+1)^4*(6784*k+16384) := by positivity
  linarith only [hh,hh']

theorem fixed_window {k : ℕ} {A : Finset ℕ} (hk : 2200 ≤ k)
    (hs : InBand k A) (ha : len k ≤ 150*(k+1)^2*A.card) :
    ∃ L p, (∀ i < depth k, p i ∈ A ∧ L ≤ p i ∧ p i < L+(len k+k-1)/k) ∧
      Universal k (depth k) p := by
  let D := len k
  let W := (D+k-1)/k
  obtain ⟨hD,hN,_⟩ := sizes hk
  change 4*(k+1) ≤ D at hD
  have hk0 : 0 < k := by omega
  have hw : k*W ≤ D+k-1 := Nat.mul_div_le _ _
  have hj : D ≤ k*W := by
    have h : D+k-1 < k*(W+1) := Nat.lt_mul_div_succ _ hk0
    rw [mul_add,mul_one] at h
    omega
  have hw0 : 0 < W := Nat.pos_of_mul_pos_left (by omega : 0 < k*W)
  have hw' : W ≤ D := by
    have := Nat.mul_le_mul_right W (show 2 ≤ k by omega)
    omega
  let f := fun u : ℕ => (u-(4*D+1))/W
  have hmap : ∀ u ∈ A, f u ∈ range (k+1) := by
    intro u hu
    have hu' : u ≤ 5*D+1 := (hs _ hu).2
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hw0).mpr (by rw [add_mul,one_mul]; omega))
  obtain ⟨i,_,hi⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (n:=k*3^(depth k-2)) hmap (by rw [card_range]; exact mass hk ha)
  let L := 4*D+1+i*W
  let Q := A.filter (fun p => f p = i)
  have hq : ∀ u ∈ Q, 0+L ≤ u ∧ u < 0+L+W := by
    intro u hu
    obtain ⟨hu,hei⟩ := mem_filter.mp hu
    have hu' : 4*D < u := (hs _ hu).1
    have h1 : f u * W ≤ u-(4*D+1) := Nat.div_mul_le_self _ _
    have h2 : u-(4*D+1) < W * (f u+1) := Nat.lt_mul_div_succ _ hw0
    rw [hei] at h1
    rw [hei,mul_add,mul_one,mul_comm W i] at h2
    unfold L
    omega
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < Q.card by exact lt_of_le_of_lt (Nat.zero_le _) hi)
  have hL : L ≤ 5*D+1 := by
    have h1 := (hq u hu).1
    have h2 : u ≤ 5*D+1 := (hs _ (mem_filter.mp hu).1).2
    omega
  obtain ⟨hd,hd',_⟩ := depth_bounds hk
  have hlo : 2*depth k*W+k ≤ L := by
    have ht := Nat.mul_le_mul_right W hd'
    unfold L
    linarith only [ht,show k*W ≤ D+k by omega,hD,Nat.zero_le (i*W)]
  have hup : k+2*depth k*(L+W) ≤ 2^k := by
    have ht := Nat.mul_le_mul hd' (show L+W ≤ 7*D by omega)
    change 16*(k+1)*D ≤ 2^k at hN
    linarith only [ht,hN,hD,Nat.zero_le (k*D)]
  obtain ⟨p,hp,hb,hsep⟩ := subsourced hk0 hd hlo hup hq hi
  have hp' (j : ℕ) (hj' : j < depth k) := (mem_filter.mp (hp j hj')).1
  refine ⟨L,p,fun j h => ⟨hp' j h,by simpa using hq _ (hp j h)⟩,close ?_ hb hsep⟩
  intro j h
  have := (bounds hk hs (hp' j h)).2
  omega

#print axioms fixed_window
end GN53.Slots

namespace GN53.Slots
open Finset Packets

def Selects (k d : ℕ) (extra : (ℕ → ℕ) → Prop) : Prop :=
  ∀ A : Finset ℕ, InBand k A → len k ≤ 150*(k+1)^2*A.card →
  ∃ p : ℕ → ℕ, (∀ i < d, p i ∈ A) ∧ extra p ∧ Universal k d p

def Narrow (k : ℕ) (p : ℕ → ℕ) : Prop :=
  ∃ L, ∀ i < depth k, L ≤ p i ∧ p i < L+(len k+k-1)/k

lemma narrow_selects {k : ℕ} (hk : 2200 ≤ k) : Selects k (depth k) (Narrow k) := by
  intro A hs ha
  obtain ⟨L,p,hp,hg⟩ := fixed_window hk hs ha
  exact ⟨p,fun i hi => (hp i hi).1,⟨L,fun i hi => (hp i hi).2⟩,hg⟩
end GN53.Slots
