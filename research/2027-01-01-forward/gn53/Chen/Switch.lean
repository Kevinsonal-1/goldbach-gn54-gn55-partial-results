import Parity
namespace GN53.Packets.Chen
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

def Mark (n a : ℕ) : Prop := ∃ r b : ℕ,
  r.Prime ∧ b.Prime ∧ n ≤ r^8 ∧ r^3 < n ∧ n ≤ b^3 ∧ r*b*b < n ∧ a = r*b

theorem mark_range {n a : ℕ} (ha : Mark n a) : n^11 ≤ a^24 ∧ a^3 < n^2 := by
  obtain ⟨r,b,_,_,h₁,h₂,h₃,h₄,rfl⟩ := ha
  have hl : r ≤ b := le_of_not_gt fun h =>
    h₂.not_ge (h₃.trans (Nat.pow_le_pow_left h.le 3))
  constructor
  · calc
      n^11 = n^3 * n^8 := by ring
      _ ≤ (r^8)^3 * (b^3)^8 := Nat.mul_le_mul (Nat.pow_le_pow_left h₁ _) (Nat.pow_le_pow_left h₃ _)
      _ = (r*b)^24 := by ring
  · calc
      (r*b)^3 = (r*b*r)*(r*b*b) := by ring
      _ ≤ (r*b*b)^2 := by rw [sq]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hl)
      _ < n^2 := Nat.pow_lt_pow_left h₄ (by decide)

def shifted (k n : ℕ) := ((range n) ×ˢ (range n)).filter fun x =>
  Mark n x.1 ∧ x.2.Prime ∧ n-5*len k ≤ x.1*x.2 ∧ x.1*x.2 < n-4*len k ∧
  ∀ l : ℕ, l.Prime → ¬ l ∣ n → l^4 < n → ¬ l ∣ n-x.1*x.2

lemma endpoint {k n p : ℕ} (hk : 2200 ≤ k) (hu : n < 2*2^k)
    (hl : 4*len k < p) : n < p^3 := by
  have hs := (step_bounds k).2
  have hw := (width_info hk).1
  have hd := (arithmetic hk).2.1
  have hw' : width k ≤ lower k := Nat.div_le_self _ _
  have h₁ : XL k < (32*step k)*(len k+1) :=
    Nat.lt_mul_div_succ _ (by have := (step_bounds k).1; omega)
  have h₂ : n < (32*step k)*(len k+1) := lt_trans hu h₁
  have h₃ : (32*step k)*(len k+1) ≤ (32*len k)*(2*len k) := by
    exact Nat.mul_le_mul (by omega) (by omega)
  calc
    n < (32*len k)*(2*len k) := h₂.trans_le h₃
    _ = 64*(len k)^2 := by ring
    _ ≤ 64*(len k)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))
    _ = (4*len k)^3 := by ring
    _ ≤ p^3 := Nat.pow_le_pow_left hl.le _

theorem switched_le {k n : ℕ} (hk : 2200 ≤ k) (hu : n < 2*2^k) :
    (swaps k n).card ≤ (shifted k n).card := by
  suffices h : swaps k n ⊆ (shifted k n).image (fun x => n-x.1*x.2) from
    (card_le_card h).trans card_image_le
  intro p hp
  obtain ⟨hs,r,b,c,hr,hb,hc,h₁,h₂,h₃,hbc,he⟩ := mem_filter.mp hp
  obtain ⟨hi,hpr,hq,_⟩ := mem_filter.mp hs
  obtain ⟨hl,hh⟩ := mem_Ioc.mp hi
  have ha : r*b*b < n := lt_of_le_of_lt (Nat.mul_le_mul_left _ hbc) (by omega)
  have hma : Mark n (r*b) := ⟨r,b,hr,hb,h₁,h₂,h₃,ha,rfl⟩
  have ha' := Nat.le_mul_of_pos_right (r*b) hc.pos
  have hc' := Nat.le_mul_of_pos_left c (Nat.mul_pos hr.pos hb.pos)
  refine mem_image.mpr ⟨(r*b,c),mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_range.mpr (by dsimp; omega),mem_range.mpr (by dsimp; omega)⟩,
      hma,hc,by dsimp; omega,by dsimp; omega,?_⟩,by dsimp; omega⟩
  intro l hprime _ hpow hd
  change l ∣ n-r*b*c at hd
  rw [show n-r*b*c=p by omega] at hd
  have hEq := (Nat.prime_dvd_prime_iff_eq hprime hpr).mp hd
  subst l
  exact hpow.not_ge ((endpoint hk hu hl).le.trans (Nat.pow_le_pow_right hpr.pos (by decide)))

def mids (n : ℕ) := (range n).filter fun r => r.Prime ∧ n ≤ r^8 ∧ r^3 < n ∧ ¬ r ∣ n
def hits (k n r : ℕ) := (Ioc (4*len k) (5*len k)).filter fun p =>
  p.Prime ∧ r ∣ n-p ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ n → l^8 < n → ¬ l ∣ n-p
def middle (k n : ℕ) := ∑ r ∈ mids n, (hits k n r).card

theorem middle_le {k n : ℕ} (hk : 2200 ≤ k) (hu : n < 2*2^k) :
    penalty k n ≤ middle k n := by
  let term := fun p r : ℕ => if p ∈ hits k n r then (1:ℕ) else 0
  have h (p : ℕ) (hp : p ∈ sift k n) : small n p ≤ ∑ r ∈ mids n, term p r := by
    obtain ⟨hi,hpr,hq,hnd,hr⟩ := mem_filter.mp hp
    have hl := (mem_Ioc.mp hi).1
    unfold small
    rw [← List.toFinset_card_of_nodup (hnd.filter _)]
    unfold term
    rw [←sum_filter,sum_const,smul_eq_mul,mul_one]
    apply card_le_card
    intro r hmem
    obtain ⟨hrm,hrp⟩ := List.mem_filter.mp (List.mem_toFinset.mp hmem)
    have hr3 := of_decide_eq_true hrp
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
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),
      hprime,hr _ hrm,hr3,hrn⟩,mem_filter.mpr ⟨hi,hpr,hd,?_⟩⟩
    intro l hlt _ hpow hd'
    exact hpow.not_ge (hr _ ((Nat.mem_primeFactorsList (by omega)).mpr ⟨hlt,hd'⟩))
  refine (sum_le_sum h).trans ?_
  rw [sum_comm]
  apply sum_le_sum
  intro r _
  unfold term
  rw [←sum_filter,sum_const,smul_eq_mul,mul_one]
  exact card_le_card fun _ hp => (mem_filter.mp hp).2

theorem build_budget {k n : ℕ} (hk : 2200 ≤ k) (hu : n < 2*2^k) (B : ℝ)
    (h₀ : (len k : ℝ) ≤ ((k:ℝ)+1)^2*B)
    (h₁ : 878*B ≤ 100*(sift k n).card)
    (h₂ : 100*(middle k n : ℝ) ≤ 1434*B)
    (h₃ : 100*(shifted k n).card ≤ 292*B) : Budget k n := by
  have h₄ : (penalty k n:ℝ) ≤ middle k n := by exact_mod_cast middle_le hk hu
  have h₅ : ((swaps k n).card:ℝ) ≤ (shifted k n).card := by exact_mod_cast switched_le hk hu
  exact ⟨B,h₀,h₁,by linarith,by linarith⟩

#print axioms mark_range
#print axioms endpoint
#print axioms switched_le
#print axioms middle_le
#print axioms build_budget
end
end GN53.Packets.Chen
