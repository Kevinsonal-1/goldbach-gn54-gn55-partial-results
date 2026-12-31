import Core9

/- Finite Chen switching for GN53. Numerical analytic bounds are inputs. -/
namespace GN53.Packets.Chen
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000

def fac (n p : ℕ) := (n-p).primeFactorsList

def sift (k n : ℕ) := (Ioc (4*len k) (5*len k)).filter fun p =>
  p.Prime ∧ 1 < n-p ∧ (fac n p).Nodup ∧ ∀ r ∈ fac n p, n ≤ r^8

def small (n p : ℕ) := ((fac n p).filter fun r => decide (r^3 < n)).length

def triple (n p : ℕ) : Prop := ∃ r b c : ℕ,
    r.Prime ∧ b.Prime ∧ c.Prime ∧ n ≤ r^8 ∧ r^3 < n ∧ n ≤ b^3 ∧ b ≤ c ∧ n-p = r*b*c

def keep (k n : ℕ) := (sift k n).filter fun p => (fac n p).length ≤ 2
def swaps (k n : ℕ) := (sift k n).filter (triple n)
def penalty (k n : ℕ) := ∑ p ∈ sift k n, small n p

lemma switch_case {k n p : ℕ} (hp : p ∈ sift k n)
    (hL : 2 < (fac n p).length) (hE : small n p < 2) :
    small n p = 1 ∧ triple n p := by
  obtain ⟨hi,_,hq,_,hr⟩ := mem_filter.mp hp
  have hpos := (mem_Ioc.mp hi).1
  have hprod : (fac n p).prod = n-p := Nat.prod_primeFactorsList (by omega)
  have hsort := (Nat.primeFactorsList_sorted (n-p)).pairwise
  change (fac n p).Pairwise (· ≤ ·) at hsort
  have hpr : ∀ r ∈ fac n p, Nat.Prime r := fun _ h => Nat.prime_of_mem_primeFactorsList h
  unfold small at *
  generalize fac n p = xs at *
  rcases xs with _|⟨r, _|⟨b, _|⟨c, t⟩⟩⟩ <;> simp at hL
  simp only [List.pairwise_cons,List.mem_cons,forall_eq_or_imp] at hsort
  have hrb : r ≤ b := hsort.1.1
  have hbc : b ≤ c := hsort.2.1.1
  simp only [List.prod_cons] at hprod
  have ht : 0 < t.prod := by
    by_contra! h
    rw [show t.prod=0 by omega] at hprod
    simp at hprod
    omega
  have hlt : r*(b*c) < n := by
    have hh := Nat.mul_le_mul_left r (Nat.mul_le_mul_left b
      (Nat.le_mul_of_pos_right c ht))
    omega
  have h₁ : r^3 < n := by
    rw [show r^3 = r*(r*r) by ring]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul hrb (hrb.trans hbc))) hlt
  have h₂ : n ≤ b^3 := by
    by_contra! hh
    simp [List.filter_cons,h₁,hh] at hE
  have ht' : t = [] := by
    by_contra hn
    obtain ⟨x,l,rfl⟩ := List.exists_cons_of_ne_nil hn
    have hcx : c ≤ x := hsort.2.2.1 x (by simp)
    rw [List.prod_cons] at hprod ht
    have hl : 0 < l.prod := Nat.pos_of_mul_pos_left ht
    have hb : b^3 ≤ b*(c*(x*l.prod)) := by
      rw [show b^3=b*(b*b) by ring]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hbc
        ((hbc.trans hcx).trans (Nat.le_mul_of_pos_right _ hl)))
    have hrr := Nat.le_mul_of_pos_left (b*(c*(x*l.prod))) (hpr r (by simp)).pos
    omega
  subst t
  have h₃ := h₂.trans (Nat.pow_le_pow_left hbc 3)
  constructor
  · simp [h₁,not_lt.mpr h₂,not_lt.mpr h₃]
  · refine ⟨r,b,c,hpr _ (by simp),hpr _ (by simp),hpr _ (by simp),
      hr _ (by simp),h₁,h₂,hbc,?_⟩
    simpa [mul_assoc] using hprod.symm

theorem chen_weight (k n : ℕ) :
    2*(sift k n).card ≤ penalty k n + (swaps k n).card + 2*(keep k n).card := by
  have h (p : ℕ) (hp : p ∈ sift k n) :
      2 ≤ small n p + (if triple n p then 1 else 0) +
        (if (fac n p).length ≤ 2 then 2 else 0) := by
    by_cases hL : (fac n p).length ≤ 2
    · split_ifs <;> omega
    by_cases hE : small n p < 2
    · obtain ⟨he,ht⟩ := switch_case hp (by omega) hE
      simp [ht,he]
    split_ifs <;> omega
  have hh := sum_le_sum h
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter] at hh
  simpa [penalty,swaps,keep,mul_comm] using hh

#print axioms switch_case
#print axioms chen_weight
end

noncomputable section
def Budget (k n : ℕ) : Prop :=
  ∃ B : ℝ, (len k : ℝ) ≤ ((k:ℝ)+1)^2 * B ∧
    878*B ≤ 100*(sift k n).card ∧
    100*(penalty k n : ℝ) ≤ 1434*B ∧
    100*(swaps k n).card ≤ 292*B

theorem supply {k n : ℕ} (hb : Budget k n) :
    len k ≤ 7*(k+1)^2*(keep k n).card := by
  obtain ⟨B,h₀,h₁,h₂,h₃⟩ := hb
  have h₄ : 2*((sift k n).card:ℝ) ≤ (penalty k n:ℝ) + (swaps k n).card +
      2*(keep k n).card := by exact_mod_cast chen_weight k n
  have h : B ≤ 7*((keep k n).card:ℝ) := by
    linarith [Nat.cast_nonneg (α:=ℝ) (keep k n).card]
  have ht : (len k:ℝ) ≤ 7*((k:ℝ)+1)^2*(keep k n).card := by
    linarith [mul_le_mul_of_nonneg_left h (sq_nonneg ((k:ℝ)+1))]
  exact_mod_cast ht

def Two (n p : ℕ) : Prop := ∃ a b : ℕ,
  a.Prime ∧ b.Prime ∧ n ≤ a^8 ∧ a < b ∧ n-p = a*b

lemma split_keep {k n p : ℕ} (hp : p ∈ keep k n) (hn : ¬ (n-p).Prime) :
    Two n p := by
  obtain ⟨hs,hL⟩ := mem_filter.mp hp
  obtain ⟨_,_,hq,hd,hr⟩ := mem_filter.mp hs
  have hprod : (fac n p).prod = n-p := Nat.prod_primeFactorsList (by omega)
  have hsort : (fac n p).Pairwise (· ≤ ·) := (Nat.primeFactorsList_sorted (n-p)).pairwise
  have hpr : ∀ r ∈ fac n p, Nat.Prime r := fun _ h => Nat.prime_of_mem_primeFactorsList h
  generalize fac n p = xs at *
  rcases xs with _|⟨a, _|⟨b, _|⟨c, t⟩⟩⟩
  · simp at hprod
    omega
  · simp at hprod
    exact (hn (hprod ▸ hpr a (by simp) : Nat.Prime (n-p))).elim
  · simp at hd hsort
    exact ⟨a,b,hpr _ (by simp),hpr _ (by simp),hr _ (by simp),
      lt_of_le_of_ne hsort hd,by simpa using hprod.symm⟩
  · simp at hL

def Batch (k : ℕ) (A : Finset ℕ) : Prop :=
  ∃ i < bins k, ∃ p : ℕ → ℕ,
    (∀ j < k/3, p j ∈ A ∧ tile k i ≤ p j ∧ p j < tile k i+width k ∧
      5 ≤ p j ∧ p j < 2^k/2 ∧ (p j).Prime) ∧
    ∀ r ≥ 2^k, FullGap k r p

lemma pack {k n : ℕ} (hk : 2200 ≤ k) {A : Finset ℕ}
    (ha : A ⊆ keep k n) (hc : bins k * limit k < A.card) : Batch k A := by
  have h0 : 0 < width k := by have := (width_info hk).1; omega
  have hdata (p : ℕ) (hp : p ∈ A) :
      slot k p ∈ range (bins k) ∧ tile k (slot k p) ≤ p ∧
      p < tile k (slot k p)+width k ∧ p.Prime := by
    obtain ⟨hi,hpr,_⟩ := mem_filter.mp (mem_filter.mp (ha hp)).1
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
    have hi' : slot k p < bins k := Nat.lt_succ_of_le
      (Nat.div_le_div_right (show p-baseL k ≤ len k by unfold baseL; omega))
    have h₁ := Nat.div_mul_le_self (p-baseL k) (width k)
    have h₂ := Nat.lt_mul_div_succ (p-baseL k) h0
    rw [mul_add,mul_one,mul_comm (width k)] at h₂
    refine ⟨mem_range.mpr hi',?_,?_,hpr⟩ <;> unfold tile slot baseL at * <;> omega
  obtain ⟨i,hi,hcnt⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (n:=limit k) (fun p hp => (hdata p hp).1) (by rw [card_range]; exact hc)
  obtain ⟨hf,h₁,h₂⟩ := tile_geometry hk (mem_range.mp hi)
  have hspan (p : ℕ) (hp : p ∈ A.filter (fun x => slot k x = i)) :
      tile k i ≤ p ∧ p < tile k i + width k := by
    obtain ⟨hm,he⟩ := mem_filter.mp hp
    rw [←he]
    exact ⟨(hdata p hm).2.1,(hdata p hm).2.2.1⟩
  obtain ⟨p,hp,hg⟩ := span_gap hk hf hspan hcnt
  refine ⟨i,mem_range.mp hi,p,?_,hg⟩
  intro j hj
  have h := (mem_filter.mp (hp j hj)).1
  obtain ⟨hl,hu⟩ := hspan _ (hp j hj)
  exact ⟨h,hl,hu,by omega,by omega,(hdata _ h).2.2.2⟩

def exacts (k n : ℕ) := (keep k n).filter fun p => (n-p).Prime
def products (k n : ℕ) := (keep k n).filter (Two n)

theorem prime_case {k n : ℕ} (hk : 2200 ≤ k) (hn : 2^k ≤ n)
    (hc : bins k * limit k < (exacts k n).card) : target k n := by
  obtain ⟨_,_,p,hp,hg⟩ := pack hk (show exacts k n ⊆ keep k n from filter_subset _ _) hc
  refine ⟨p,?_,hg n hn⟩
  intro j hj
  obtain ⟨hm,_,_,h₁,h₂,h₃⟩ := hp j hj
  exact ⟨h₁,h₂,h₃,(mem_filter.mp hm).2⟩

lemma overhead {k : ℕ} (hk : 2200 ≤ k) :
    64*(k+1)^2*(bins k*limit k) ≤ len k := by
  obtain ⟨ht,hw,_⟩ := arithmetic hk
  have hw' : width k ≤ lower k := Nat.div_le_self _ _
  have hh : bins k*width k ≤ len k+width k := by
    unfold bins
    rw [add_mul,one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  linarith only [Nat.mul_le_mul_left (bins k) ht,hw,hw',hh]

theorem if_failure {k n : ℕ} (hk : 2200 ≤ k) (hn : 2^k ≤ n)
    (hc : len k ≤ 7*(k+1)^2*(keep k n).card) (hf : ¬target k n) :
    len k ≤ 8*(k+1)^2*(products k n).card ∧ Batch k (products k n) := by
  have h₀ := overhead hk
  have hs : keep k n ⊆ exacts k n ∪ products k n := by
    intro p hp
    by_cases h : (n-p).Prime
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,h⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hp,split_keep hp h⟩)
  have h₁ := (card_le_card hs).trans (card_union_le _ _)
  have h₂ := le_of_not_gt (fun h => hf (prime_case hk hn h))
  have h₃ := Nat.mul_le_mul_left ((k+1)^2) (h₁.trans (Nat.add_le_add_right h₂ _))
  have h₄ : len k ≤ 8*(k+1)^2*(products k n).card := by linarith only [h₀,h₃,hc]
  refine ⟨h₄,pack hk (show products k n ⊆ keep k n from filter_subset _ _) ?_⟩
  have hp : 0 < len k := by
    have hd := (arithmetic hk).2.1
    have hl : 0 < lower k := by unfold lower; positivity
    omega
  by_contra! hh
  linarith only [Nat.mul_le_mul_left ((k+1)^2) hh,h₀,hp,h₄]

theorem pointwise_two {k n : ℕ} (hk : 2200 ≤ k) (hb : Budget k n) :
    Batch k (keep k n) := by
  apply pack hk (Subset.refl _)
  have hp : 0 < len k := by
    have hd := (arithmetic hk).2.1
    have hl : 0 < lower k := by unfold lower; positivity
    omega
  by_contra! hh
  linarith only [Nat.mul_le_mul_left ((k+1)^2) hh,overhead hk,hp,supply hb]

#print axioms supply
#print axioms split_keep
#print axioms pack
#print axioms prime_case
#print axioms overhead
#print axioms if_failure
#print axioms pointwise_two
end
end GN53.Packets.Chen
