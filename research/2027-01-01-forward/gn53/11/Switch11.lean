import Slice11
/- Adapted from the finite maps in knapsack-chen/Switch.lean.
   The label uses the two smallest factors in the sorted list. -/
namespace GN53.Packets.Slice
open Finset Chen
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

def Mark (n a : ℕ) (L : Prop) : Prop :=
  ∃ r b : ℕ, Mid n r b ∧ a = r*b ∧ (L ↔ light n r)

lemma range_mark {n a : ℕ} {L : Prop} (ha : Mark n a L) :
    n^10 ≤ a^24 ∧ a^3 < n^2 ∧ (¬ L → n^14 ≤ a^24) := by
  obtain ⟨r,b,⟨_,_,hr,hrb,hb,hlt⟩,rfl,he⟩ := ha
  refine ⟨?_,?_,?_⟩
  · rw [mul_pow,show n^10 = n^3*n^7 by ring]
    exact Nat.mul_le_mul ((Nat.pow_le_pow_left hr 3).trans_eq (by rw [←pow_mul])) hb
  · calc
      (r*b)^3 = (r*b*r)*(r*b*b) := by ring
      _ ≤ (r*b*b)^2 := by rw [sq]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hrb)
      _ < n^2 := Nat.pow_lt_pow_left hlt (by decide)
  · intro h
    have hx : n^7 ≤ r^24 := le_of_not_gt (fun ht => h (he.mpr ht))
    rw [mul_pow,show n^14 = n^7*n^7 by ring]
    exact Nat.mul_le_mul hx hb

def switched (k n : ℕ) (L : Prop) := ((range n) ×ˢ (range n)).filter fun x =>
  Mark n x.1 L ∧ x.2.Prime ∧ n-5*len k ≤ x.1*x.2 ∧ x.1*x.2 < n-4*len k ∧
  ∀ l : ℕ, l.Prime → ¬ l ∣ n → l^4 < n → ¬ l ∣ n-x.1*x.2

lemma shifted_le {k n : ℕ} (hk : 2200 ≤ k) (hu : n < 2*2^k) (L : Prop) :
    (pool k n L).card ≤ (switched k n L).card := by
  suffices h : pool k n L ⊆ (switched k n L).image (fun x => n-x.1*x.2) from
    (card_le_card h).trans card_image_le
  intro p hp
  obtain ⟨hs,r,b,c,hm,hc,_,he,hlit⟩ := mem_filter.mp hp
  obtain ⟨hi,hpr,hq,_⟩ := mem_filter.mp hs
  obtain ⟨hl,hh⟩ := mem_Ioc.mp hi
  have hma : Mark n (r*b) L := ⟨r,b,hm,rfl,hlit⟩
  have ha' := Nat.le_mul_of_pos_right (r*b) hc.pos
  have hc' := Nat.le_mul_of_pos_left c (Nat.mul_pos hm.1.pos hm.2.1.pos)
  refine mem_image.mpr ⟨(r*b,c),mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_range.mpr (by dsimp; omega),mem_range.mpr (by dsimp; omega)⟩,
      hma,hc,by dsimp; omega,by dsimp; omega,?_⟩,by dsimp; omega⟩
  intro l hprime _ hpow hd
  change l ∣ n-r*b*c at hd
  rw [show n-r*b*c=p by omega] at hd
  have hEq := (Nat.prime_dvd_prime_iff_eq hprime hpr).mp hd
  subst l
  exact hpow.not_ge ((endpoint hk hu hl).le.trans (Nat.pow_le_pow_right hpr.pos (by decide)))

lemma below {r n : ℕ} (hl : light n r) (hn : 1 ≤ n) : r^3 < n := by
  by_contra! h
  have ht := (Nat.pow_le_pow_right hn (by decide : 7 ≤ 8)).trans (Nat.pow_le_pow_left h 8)
  rw [← pow_mul] at ht
  exact hl.not_ge ht

def marked (n : ℕ) := (mids n).filter (light n)
def total (k n : ℕ) := ∑ r ∈ marked n, (hits k n r).card

lemma total_le {k n : ℕ} (hk : 2200 ≤ k) (hu : n < 2*2^k) :
    charge k n ≤ total k n := by
  let term := fun p r : ℕ => if p ∈ hits k n r then (1:ℕ) else 0
  have h (p : ℕ) (hp : p ∈ sift k n) : hitsCount n p ≤ ∑ r ∈ marked n, term p r := by
    obtain ⟨hi,hpr,hq,hnd,hr⟩ := mem_filter.mp hp
    have hl := (mem_Ioc.mp hi).1
    unfold hitsCount
    rw [← List.toFinset_card_of_nodup (hnd.filter _)]
    unfold term
    rw [←sum_filter,sum_const,smul_eq_mul,mul_one]
    apply card_le_card
    intro r hmem
    obtain ⟨hrm,hrp⟩ := List.mem_filter.mp (List.mem_toFinset.mp hmem)
    have hlight := of_decide_eq_true hrp
    have hr3 := below hlight (by omega)
    have hprime := Nat.prime_of_mem_primeFactorsList hrm
    have hd := Nat.dvd_of_mem_primeFactorsList hrm
    have hrn : ¬ r ∣ n := by
      intro hh
      have ha : r ∣ p := by
        rw [show p=n-(n-p) by omega]
        exact Nat.dvd_sub hh hd
      have he := (Nat.prime_dvd_prime_iff_eq hprime hpr).mp ha
      subst r
      exact hr3.not_ge (endpoint hk hu hl).le
    have hb := Nat.le_of_mem_primeFactorsList hrm
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),
      hprime,hr _ hrm,hr3,hrn⟩,hlight⟩,mem_filter.mpr ⟨hi,hpr,hd,?_⟩⟩
    intro l hlt _ hpow hd'
    exact hpow.not_ge (hr _ ((Nat.mem_primeFactorsList (by omega)).mpr ⟨hlt,hd'⟩))
  refine (sum_le_sum h).trans ?_
  rw [sum_comm]
  apply sum_le_sum
  intro r _
  unfold term
  rw [←sum_filter,sum_const,smul_eq_mul,mul_one]
  exact card_le_card fun _ hp => (mem_filter.mp hp).2

def loss (k n : ℕ) := total k n + (switched k n True).card + 2*(switched k n False).card

theorem counts {k n : ℕ} (hk : 2200 ≤ k) (hu : n < 2*2^k) :
    2*(sift k n).card ≤ loss k n + 2*(keep k n).card := by
  unfold loss
  have h := two_weights k n
  have h₀ := total_le hk hu
  have h₁ := shifted_le hk hu True
  have h₂ := shifted_le hk hu False
  omega
#print axioms range_mark
#print axioms shifted_le
#print axioms total_le
#print axioms counts
end
end GN53.Packets.Slice
