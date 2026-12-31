import Mathlib

section
section
section
section
section
section
/- GN54 Josephus partial results only. The all-block lower bound is open. -/

open Finset
namespace Josephus

def seats (n : ℕ) := (Ico 3 n).filter Nat.Prime
def bound (k : ℕ) := k^3 * Nat.clog 2 (k^4) + 1
noncomputable def label (j : ℕ) := Nat.nth Nat.Prime (j + 1)

theorem growth (k : ℕ) (hk : 18 ≤ k) : 2 * k^4 ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h : (k+1)^4 ≤ 2 * k^4 := by
      obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le hk
      rw [ha]
      ring_nf
      omega
    rw [pow_succ (2 : ℕ) k]
    omega

theorem limit (k : ℕ) (hk : 18 ≤ k) :
    4 ≤ bound k ∧ bound k < k^4 ∧ k^3 < Nat.primeCounting (bound k) := by
  have h3 : 18^3 ≤ k^3 := Nat.pow_le_pow_left hk 3
  have h4 : 18^4 ≤ k^4 := Nat.pow_le_pow_left hk 4
  have hd : 0 < Nat.clog 2 (k^4) := (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).2 (by norm_num; omega)
  have he : Nat.clog 2 (k^4) + 1 ≤ k := by
    have h := growth k hk
    have ha : k^4 ≤ 2^(k-1) := by
      have hb : 2^k = 2^(k-1)*2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      omega
    have := (Nat.clog_le_iff_le_pow Nat.one_lt_two).2 ha
    omega
  have hb : 4 ≤ bound k := by
    unfold bound
    have h := Nat.mul_le_mul_left (k^3) hd
    omega
  have hx : bound k < k^4 := by
    have h := Nat.mul_le_mul_left (k^3) he
    rw [mul_add, mul_one, ← pow_succ, show (3:ℕ)+1 = 4 by rfl] at h
    unfold bound
    omega
  refine ⟨hb, hx, ?_⟩
  have hl : Real.log (bound k) ≤ (Nat.clog 2 (k^4) : ℝ) * Real.log 2 := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    exact_mod_cast hx.le.trans (Nat.le_pow_clog Nat.one_lt_two (k^4))
  have hp : 0 < Real.log (bound k) := Real.log_pos (by exact_mod_cast (show 1 < bound k by omega))
  have hp2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hi := (div_le_iff₀ hp).mp (Chebyshev.pi_ge_of_four_le hb)
  by_contra! h
  have hm : ((Nat.primeCounting (bound k) : ℝ) * Real.log (bound k)) ≤
      (k : ℝ)^3 * ((Nat.clog 2 (k^4) : ℝ) * Real.log 2) :=
    mul_le_mul (by exact_mod_cast h) hl hp.le (by positivity)
  have hh := hi.trans hm
  unfold bound at hh
  push_cast at hh
  linarith

theorem seat_count (n : ℕ) (hn : 3 ≤ n) :
    (seats n).card + 1 = Nat.primeCounting' n := by
  have h : insert 2 (seats n) = n.primesBelow := by
    ext p
    simp only [mem_insert, seats, mem_filter, mem_Ico, Nat.mem_primesBelow]
    constructor
    · rintro (rfl | ⟨⟨_, hl⟩, hp⟩)
      · exact ⟨hn, Nat.prime_two⟩
      · exact ⟨hl, hp⟩
    · rintro ⟨hl, hp⟩
      have := hp.two_le
      by_cases he : p = 2
      · exact Or.inl he
      · exact Or.inr ⟨⟨by omega,hl⟩,hp⟩
  rw [← Nat.primesBelow_card_eq_primeCounting', ← h, card_insert_of_notMem]
  simp [seats]

theorem size (n : ℕ) (hn : 262144 ≤ n) :
    (Nat.log 2 n)^3 ≤ (seats n).card := by
  have hk : 18 ≤ Nat.log 2 n := Nat.le_log_of_pow_le Nat.one_lt_two hn
  have hu := (growth _ hk).trans (Nat.pow_log_le_self 2 (by omega : n ≠ 0))
  obtain ⟨_,hx,hc⟩ := limit _ hk
  have ht := Nat.monotone_primeCounting' (show bound (Nat.log 2 n)+1 ≤ n by omega)
  rw [Nat.primeCounting_eq_primeCounting'_succ] at hc
  have := seat_count n (by omega)
  omega

theorem label_le {k j : ℕ} (hk : 18 ≤ k) (hj : j < k^3) : label j ≤ bound k := by
  by_contra! h
  have ha := Nat.monotone_primeCounting' (show bound k + 1 ≤ label j from h)
  rw [← Nat.primeCounting_eq_primeCounting'_succ, label, Nat.primeCounting'_nth_eq] at ha
  have := (limit _ hk).2.2
  omega

#print axioms size
#print axioms label_le
end Josephus

open Finset
namespace Josephus

def rankHit (n j : ℕ) : Prop :=
  ∃ p ∈ seats n, ((seats n).filter (fun q => q < p)).card = j ∧ Nat.Prime (n-p)

theorem rank_eq {n p : ℕ} (hp : p ∈ seats n) :
    ((seats n).filter (fun q => q < p)).card + 1 = Nat.primeCounting' p := by
  obtain ⟨⟨ha,hb⟩,_⟩ := mem_filter.mp hp |>.imp_left mem_Ico.mp
  have he : ((seats n).filter (fun q => q < p)) = seats p := by
    ext q
    simp only [seats, mem_filter, mem_Ico]
    grind
  rw [he, seat_count _ ha]

theorem label_mem {n j : ℕ} (hn : 262144 ≤ n) (hj : j < (Nat.log 2 n)^3) :
    label j ∈ seats n := by
  have hk : 18 ≤ Nat.log 2 n := Nat.le_log_of_pow_le Nat.one_lt_two hn
  have hu := (growth _ hk).trans (Nat.pow_log_le_self 2 (by omega : n ≠ 0))
  have hl := (label_le hk hj).trans_lt (limit _ hk).2.1
  have hg : j+1+2 ≤ label j := Nat.add_two_le_nth_prime _
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩,
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _⟩

theorem rank_iff {n j : ℕ} (hn : 262144 ≤ n) (hj : j < (Nat.log 2 n)^3) :
    rankHit n j ↔ Nat.Prime (n - label j) := by
  constructor
  · rintro ⟨p,hp,he,hr⟩
    have hc := rank_eq hp
    rw [he] at hc
    have hl : label j = p := by
      rw [label, hc]
      exact Nat.nth_count (mem_filter.mp hp).2
    rwa [hl]
  · intro hr
    have hp := label_mem hn hj
    refine ⟨label j,hp,?_,hr⟩
    have hc := rank_eq hp
    rw [label, Nat.primeCounting'_nth_eq] at hc
    exact Nat.succ.inj hc

def pos (c a : ℕ) : ℕ → ℕ
  | 0 | 1 | 2 => a
  | i+3 => (pos c a (i+2)+c) % (i+3)

theorem pos_step (c a i : ℕ) (hi : 3 ≤ i) :
    pos c a i = (pos c a (i-1)+c)%i := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [add_comm 3 r]
  rfl

theorem positions (c m : ℕ) (hm : 2 ≤ m) :
    pos c 0 m < m ∧ pos c 1 m < m ∧ pos c 0 m ≠ pos c 1 m := by
  induction m, hm using Nat.le_induction with
  | base => simp [pos]
  | succ m hm ih =>
    rw [pos_step c 0 _ (by omega), pos_step c 1 _ (by omega), Nat.add_sub_cancel]
    refine ⟨Nat.mod_lt _ (by omega),Nat.mod_lt _ (by omega),?_⟩
    intro h
    have he := Nat.ModEq.add_right_cancel' c (show (pos c 0 m + c) ≡ (pos c 1 m + c) [MOD m+1] from h)
    exact ih.2.2 (he.eq_of_lt_of_lt (by omega) (by omega))

def valid (n m c : ℕ) : Prop :=
  ∃ f g : ℕ → ℕ, f 2 = 0 ∧ g 2 = 1 ∧
    (∀ i ∈ Icc 3 m, f i = (f (i-1)+c)%i ∧ g i = (g (i-1)+c)%i) ∧
    rankHit n (f m) ∧ rankHit n (g m)

noncomputable def residual (n m c a : ℕ) := n - label (pos c a m)

theorem cubic {n : ℕ} (hn : 262144 ≤ n) : 2 ≤ (Nat.log 2 n)^3 := by
  have hk : 18 ≤ Nat.log 2 n := Nat.le_log_of_pow_le Nat.one_lt_two hn
  exact le_trans (by decide : 2 ≤ 18^3) (Nat.pow_le_pow_left hk 3)

theorem valid_iff {n m c : ℕ} (hn : 262144 ≤ n) (hm : m = (Nat.log 2 n)^3) :
    valid n m c ↔ Nat.Prime (residual n m c 0) ∧ Nat.Prime (residual n m c 1) := by
  have h2 : 2 ≤ m := hm.symm ▸ cubic hn
  obtain ⟨h0,h1,_⟩ := positions c m h2
  unfold residual
  rw [← rank_iff hn (h0.trans_eq hm), ← rank_iff hn (h1.trans_eq hm)]
  constructor
  · rintro ⟨f,g,hf,hg,hs,hh⟩
    have hu : ∀ i, 2 ≤ i → i ≤ m → f i = pos c 0 i ∧ g i = pos c 1 i := by
      intro i hi
      induction i, hi using Nat.le_induction with
      | base => exact fun _ => ⟨hf,hg⟩
      | succ i hi ih =>
        intro h
        obtain ⟨ha,hb⟩ := hs (i+1) (mem_Icc.mpr ⟨by omega,h⟩)
        obtain ⟨hd,he⟩ := ih (by omega)
        rw [ha,hb,pos_step c 0 _ (by omega),pos_step c 1 _ (by omega),Nat.add_sub_cancel,hd,he]
        exact ⟨rfl,rfl⟩
    rw [← (hu m h2 le_rfl).1, ← (hu m h2 le_rfl).2]
    exact hh
  · intro hh
    exact ⟨pos c 0,pos c 1,rfl,rfl,fun i hi =>
      ⟨pos_step _ _ _ (mem_Icc.mp hi).1,pos_step _ _ _ (mem_Icc.mp hi).1⟩,hh⟩

noncomputable def wins (n m : ℕ) := (Icc 1 m).filter (fun c =>
  Nat.Prime (residual n m c 0) ∧ Nat.Prime (residual n m c 1))

def Frozen : Prop := by
  classical
  exact
    ∀ n : ℕ, 262144 ≤ n → Even n →
      let k := Nat.log 2 n
      let M := k^3
      let P := (Finset.Ico 3 n).filter Nat.Prime
      let H := fun j : ℕ => ∃ p ∈ P, (P.filter (fun q => q < p)).card = j ∧ Nat.Prime (n-p)
      M ≤ P.card ∧ k/3 ≤ ((Finset.Icc 1 M).filter (fun c =>
        ∃ f g : ℕ → ℕ, f 2 = 0 ∧ g 2 = 1 ∧
          (∀ i ∈ Finset.Icc 3 M, f i = (f (i-1)+c)%i ∧ g i = (g (i-1)+c)%i) ∧
          H (f M) ∧ H (g M))).card

theorem reduction : Frozen ↔
    ∀ n : ℕ, 262144 ≤ n → Even n → Nat.log 2 n / 3 ≤ (wins n ((Nat.log 2 n)^3)).card := by
  classical
  have eqn (n : ℕ) (hn : 262144 ≤ n) :
      ((Icc 1 ((Nat.log 2 n)^3)).filter (valid n ((Nat.log 2 n)^3))) =
      wins n ((Nat.log 2 n)^3) := by
    ext c
    simp only [wins, mem_filter, valid_iff hn rfl]
  constructor
  · intro h n hn he
    rw [← eqn n hn]
    exact (h n hn he).2
  · intro h n hn he
    have hh := h n hn he
    rw [← eqn n hn] at hh
    exact ⟨size n hn, hh⟩

#print axioms reduction
#print axioms positions
end Josephus

open Finset
namespace Josephus

theorem residual_bounds {n m c a : ℕ} (hn : 262144 ≤ n)
    (hm : m = (Nat.log 2 n)^3) (ha : a ≤ 1) :
    n < 2 * residual n m c a ∧ residual n m c a < n ∧ 2 ≤ residual n m c a := by
  have hk : 18 ≤ Nat.log 2 n := Nat.le_log_of_pow_le Nat.one_lt_two hn
  have hu := (growth _ hk).trans (Nat.pow_log_le_self 2 (by omega : n ≠ 0))
  obtain ⟨h0,h1,_⟩ := positions c m (hm.symm ▸ cubic hn)
  have hj : pos c a m < (Nat.log 2 n)^3 := by
    interval_cases a <;> omega
  have hl := (label_le hk hj).trans_lt (limit _ hk).2.1
  have hg := (mem_Ico.mp (mem_filter.mp (label_mem hn hj)).1).1
  unfold residual
  omega

/-- A composite left after the small-prime sieve has exactly two prime factors
    counted with multiplicity, as soon as the cube of the cutoff reaches n. -/
theorem two_factors {x z : ℕ} (hx : 2 ≤ x) (hz : x < z^3) (hf : z < x.minFac) :
    ¬ x.Prime ↔ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ z < p ∧ p ≤ q ∧ x = p*q := by
  constructor
  · intro hc
    have hp := Nat.minFac_prime (by omega : x ≠ 1)
    have hq := Nat.minFac_le_div (by omega : 0 < x) hc
    have he := Nat.mul_div_cancel' (Nat.minFac_dvd x)
    refine ⟨x.minFac, x / x.minFac, hp, ?_, hf, hq, he.symm⟩
    by_contra h
    have hq2 := hp.two_le.trans hq
    have ht := Nat.minFac_prime (by omega : x / x.minFac ≠ 1)
    have hd : x / x.minFac ∣ x := ⟨x.minFac, by rw [mul_comm]; exact he.symm⟩
    have hr := Nat.minFac_le_of_dvd ht.two_le ((Nat.minFac_dvd _).trans hd)
    have hs := Nat.minFac_sq_le_self (by omega : 0 < x / x.minFac) h
    have hu : z^2 ≤ x / x.minFac := (Nat.pow_le_pow_left (hf.le.trans hr) 2).trans hs
    have hw := Nat.mul_le_mul hf.le hu
    rw [he, ← pow_succ'] at hw
    exact (not_le_of_gt hz) hw
  · rintro ⟨p,q,hp,hq,_,_,he⟩ hh
    have h := (Nat.dvd_prime hh).mp (show p ∣ x from ⟨q,he⟩)
    have hl : p * 1 < p*q := Nat.mul_lt_mul_of_pos_left hq.one_lt hp.pos
    have := hp.one_lt
    omega

noncomputable def rough (n m z : ℕ) := (Icc 1 m).filter fun c =>
  z < (residual n m c 0).minFac ∧ z < (residual n m c 1).minFac

noncomputable def loss (n m z a : ℕ) := (rough n m z).filter fun c =>
  (residual n m c a).minFac ^ 2 ≤ residual n m c a

theorem loss_iff {x : ℕ} (hx : 2 ≤ x) : x.minFac^2 ≤ x ↔ ¬ x.Prime := by
  constructor
  · intro hl hp
    rw [hp.minFac_eq, sq] at hl
    have ht := Nat.mul_lt_mul_of_pos_left hp.one_lt hp.pos
    omega
  · exact Nat.minFac_sq_le_self (by omega)

theorem loss_arithmetic {n m c a z : ℕ} (hn : 262144 ≤ n)
    (hm : m = (Nat.log 2 n)^3) (ha : a ≤ 1) (hz : n ≤ z^3)
    (hc : c ∈ rough n m z) :
    c ∈ loss n m z a ↔ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ z < p ∧ p ≤ q ∧
      n = label (pos c a m) + p*q := by
  obtain ⟨_,hu,hx⟩ := residual_bounds (c := c) hn hm ha
  have hf : z < (residual n m c a).minFac := by
    have ht := (mem_filter.mp hc).2
    interval_cases a <;> tauto
  rw [loss, mem_filter, and_iff_right hc, loss_iff hx, two_factors hx (hu.trans_le hz) hf]
  unfold residual at *
  simp only [show ∀ t : ℕ, n - label (pos c a m) = t ↔ n = label (pos c a m) + t by
    intro t; omega]

theorem accounting {n m z : ℕ} (hn : 262144 ≤ n)
    (hm : m = (Nat.log 2 n)^3) (hz : 2*z ≤ n) :
    (wins n m).card + (loss n m z 0).card + (loss n m z 1).card =
    (rough n m z).card + (loss n m z 0 ∩ loss n m z 1).card := by
  have he : wins n m = rough n m z \ (loss n m z 0 ∪ loss n m z 1) := by
    ext c
    obtain ⟨ha,_,hx⟩ := residual_bounds (c := c) hn hm (by decide : 0 ≤ 1)
    obtain ⟨hb,_,hy⟩ := residual_bounds (c := c) hn hm (by decide : 1 ≤ 1)
    simp only [wins, mem_filter, mem_sdiff, mem_union, loss, rough, loss_iff hx, loss_iff hy]
    constructor
    · rintro ⟨hc,hp,hq⟩
      rw [hp.minFac_eq,hq.minFac_eq]
      exact ⟨⟨hc,by omega,by omega⟩,by tauto⟩
    · tauto
  have hs : loss n m z 0 ∪ loss n m z 1 ⊆ rough n m z :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  rw [he]
  have := card_sdiff_add_card_eq_card hs
  have := card_union_add_card_inter (loss n m z 0) (loss n m z 1)
  omega

theorem lower {n m z : ℕ} (hn : 262144 ≤ n)
    (hm : m = (Nat.log 2 n)^3) (hz : 2*z ≤ n) :
    (rough n m z).card - ((loss n m z 0).card + (loss n m z 1).card) ≤ (wins n m).card := by
  have := accounting hn hm hz
  omega

#print axioms accounting
#print axioms loss_arithmetic
#print axioms lower
end Josephus

open Finset
namespace Josephus

noncomputable def survives (m z : ℕ) (r : ℕ → ℕ) : Finset ℕ :=
  (Icc 1 m).filter fun c => ∀ p ∈ Nat.primesLE z,
    label (pos c 0 m) % p ≠ r p % p ∧ label (pos c 1 m) % p ≠ r p % p

theorem residue_iff {x n z : ℕ} (hl : x < n) (hx : 2 ≤ n-x) :
    z < (n-x).minFac ↔ ∀ p ∈ Nat.primesLE z, x % p ≠ n % p := by
  constructor
  · intro h p hp he
    obtain ⟨hle,hp'⟩ := Nat.mem_primesLE.mp hp
    have hd := (Nat.modEq_iff_dvd' hl.le).mp he
    exact (h.not_ge ((Nat.minFac_le_of_dvd hp'.two_le hd).trans hle))
  · intro h
    by_contra! hu
    exact h (n-x).minFac (Nat.mem_primesLE.mpr ⟨hu,Nat.minFac_prime (by omega)⟩)
      ((Nat.modEq_iff_dvd' hl.le).mpr (Nat.minFac_dvd _))

theorem rough_eq {n m : ℕ} (hn : 262144 ≤ n) (hm : m = (Nat.log 2 n)^3) (z : ℕ) :
    rough n m z = survives m z (fun _ => n) := by
  ext c
  have hx := (residual_bounds (c := c) hn hm (by decide : 0 ≤ 1)).2.2
  have hy := (residual_bounds (c := c) hn hm (by decide : 1 ≤ 1)).2.2
  unfold residual at hx hy
  simp only [rough, survives, mem_filter]
  unfold residual
  rw [residue_iff (z := z) (by omega) hx, residue_iff (z := z) (by omega) hy]
  simp only [forall_and]

noncomputable def blocked (m z : ℕ) (r : ℕ → ℕ) (p : ℕ) :=
  (survives m z r).filter fun c =>
    label (pos c 0 m) % p = r p % p ∨ label (pos c 1 m) % p = r p % p

def medium (z y : ℕ) := (Ioc z y).filter Nat.Prime

theorem modular_bound {n m z y : ℕ} (hn : 262144 ≤ n) (hm : m = (Nat.log 2 n)^3)
    (hy : n ≤ y^2) :
    (survives m z (fun _ => n)).card ≤ (wins n m).card +
      ∑ p ∈ medium z y, (blocked m z (fun _ => n) p).card := by
  let r := fun _ : ℕ => n
  have hs : survives m z r ⊆ wins n m ∪ (medium z y).biUnion (blocked m z r) := by
    intro c hc
    have hmem := (mem_filter.mp hc).1
    have hh : c ∈ rough n m z := by rw [rough_eq hn hm z]; exact hc
    have aux (a : ℕ) (ha : a ≤ 1) (hbad : ¬ (residual n m c a).Prime) :
        c ∈ (medium z y).biUnion (blocked m z r) := by
      obtain ⟨_,ht,hx⟩ := residual_bounds (c := c) hn hm ha
      have hf : z < (residual n m c a).minFac := by
        have h := (mem_filter.mp hh).2
        interval_cases a <;> tauto
      have hp := Nat.minFac_prime (by omega : residual n m c a ≠ 1)
      have hu := (Nat.minFac_sq_le_self (by omega : 0 < residual n m c a) hbad).trans
        (ht.le.trans hy)
      have hle : (residual n m c a).minFac ≤ y := by
        by_contra! h
        exact hu.not_gt (Nat.pow_lt_pow_left h (by decide))
      refine mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hf,hle⟩,hp⟩,
        mem_filter.mpr ⟨hc,?_⟩⟩
      unfold residual at hx
      have he : label (pos c a m) % (residual n m c a).minFac =
          r (residual n m c a).minFac % (residual n m c a).minFac :=
        (Nat.modEq_iff_dvd' (show label (pos c a m) ≤ n by omega)).mpr (Nat.minFac_dvd _)
      interval_cases a
      · exact Or.inl he
      · exact Or.inr he
    apply mem_union.mpr
    by_cases h0 : (residual n m c 0).Prime
    · by_cases h1 : (residual n m c 1).Prime
      · exact Or.inl (mem_filter.mpr ⟨hmem,h0,h1⟩)
      · exact Or.inr (aux 1 le_rfl h1)
    · exact Or.inr (aux 0 (by decide) h0)
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))

/-- If the residues at the larger primes are chosen independently, even
    prescribing all small residues in advance does not prevent complete cover. -/
theorem free_residue_cover (m z y : ℕ) (hc : z+m < Nat.primeCounting y) (s : ℕ → ℕ) :
    ∃ r : ℕ → ℕ, (∀ p ≤ z, r p = s p) ∧ survives m y r = ∅ := by
  let r := fun p : ℕ => if p ≤ z then s p else label (pos (Nat.primeCounting' p - z) 0 m)
  refine ⟨r, fun p hp => ite_eq_left hp, eq_empty_iff_forall_notMem.mpr ?_⟩
  intro c h
  obtain ⟨hi,hu⟩ := mem_filter.mp h
  have hle := (mem_Icc.mp hi).2
  let p := Nat.nth Nat.Prime (z+c)
  have hb : z < p := by
    have ht : z+c+2 ≤ p := Nat.add_two_le_nth_prime _
    omega
  have hl : p < y+1 := Nat.nth_lt_of_lt_count
    (p := Nat.Prime) (n := y+1) (k := z+c) ((Nat.add_le_add_left hle z).trans_lt hc)
  have hp : p ∈ Nat.primesLE y :=
    Nat.mem_primesLE.mpr ⟨by omega,Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _⟩
  have he : r p = label (pos c 0 m) := by
    simp only [r, ite_eq_right hb.not_ge]
    change label (pos (Nat.primeCounting' (Nat.nth Nat.Prime (z+c)) - z) 0 m) = _
    rw [Nat.primeCounting'_nth_eq, Nat.add_sub_cancel_left]
  exact (hu p hp).1 (by rw [he])

theorem example_cover (s : ℕ → ℕ) :
    ∃ r : ℕ → ℕ, (∀ p ≤ 2^41, r p = s p) ∧ survives (100^3) (2^49) r = ∅ := by
  apply free_residue_cover _ _ _ _ s
  have hh := Chebyshev.pi_ge_of_four_le (n := 2^49) (by norm_num)
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  simp only [Nat.cast_pow, Nat.cast_ofNat] at hh
  rw [Real.log_pow, div_le_iff₀ (by positivity)] at hh
  by_contra! h
  have hn : (Nat.primeCounting (2^49) : ℝ) ≤ 2^41 + 100^3 := by exact_mod_cast h
  have he := mul_le_mul_of_nonneg_right hn hp.le
  generalize Nat.primeCounting (2^49) = t at hh he
  norm_num at hh he
  linarith

#print axioms example_cover
#print axioms rough_eq
#print axioms modular_bound
end Josephus

open Finset
namespace Josephus

def cutoff (k : ℕ) := 2^((k+2)/2)

theorem range_cutoff {k n : ℕ} (hk : 18 ≤ k) (ha : 2^k ≤ n) (hb : n < 2^(k+1)) :
    2 * cutoff k ≤ n ∧ n < cutoff k ^ 2 := by
  constructor
  · unfold cutoff
    rw [← pow_succ']
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : (k+2)/2+1 ≤ k)).trans ha
  · unfold cutoff
    rw [← pow_mul]
    exact hb.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))

theorem wins_exact {n m y : ℕ} (hn : 262144 ≤ n) (hm : m = (Nat.log 2 n)^3)
    (hy : 2*y ≤ n) (hs : n < y^2) : wins n m = survives m y (fun _ => n) := by
  rw [← rough_eq hn hm y]
  ext c
  have aux (a : ℕ) (ha : a ≤ 1) :
      (residual n m c a).Prime ↔ y < (residual n m c a).minFac := by
    obtain ⟨hl,ht,hx⟩ := residual_bounds (c := c) hn hm ha
    constructor
    · intro hp
      rw [hp.minFac_eq]
      omega
    · intro hh
      by_contra hp
      have he := Nat.minFac_sq_le_self (by omega : 0 < residual n m c a) hp
      exact (ht.trans hs).not_ge ((Nat.pow_le_pow_left hh.le 2).trans he)
  simp only [wins, rough, mem_filter, aux 0 (by decide), aux 1 le_rfl]

theorem block_iff : Frozen ↔ ∀ k : ℕ, 18 ≤ k →
    ∀ n : ℕ, 2^k ≤ n → n < 2^(k+1) → Even n →
      k/3 ≤ (survives (k^3) (cutoff k) (fun _ => n)).card := by
  rw [reduction]
  constructor
  · intro h k hk n ha hb he
    have hn : 262144 ≤ n := (Nat.pow_le_pow_right (by decide : 0 < 2) hk).trans ha
    have hm := Nat.log_eq_of_pow_le_of_lt_pow ha hb
    obtain ⟨hy,hs⟩ := range_cutoff hk ha hb
    have hh := h n hn he
    rw [wins_exact hn rfl hy hs,hm] at hh
    exact hh
  · intro h n hn he
    have hk : 18 ≤ Nat.log 2 n := Nat.le_log_of_pow_le Nat.one_lt_two hn
    have ha := Nat.pow_log_le_self 2 (by omega : n ≠ 0)
    have hb := Nat.lt_pow_succ_log_self Nat.one_lt_two n
    obtain ⟨hy,hs⟩ := range_cutoff hk ha hb
    rw [wins_exact hn rfl hy hs]
    exact h _ hk n ha hb he

/-- Loss of the size constraint alone suffices for a complete cover. -/
theorem no_size_cover :
    ∃ n : ℕ, Even n ∧ survives (100^3) (cutoff 100) (fun _ => n) = ∅ := by
  obtain ⟨r,hr,he⟩ := example_cover (fun _ => 0)
  let t := Nat.primesLE (2^49)
  have ht : ∀ p ∈ t, p ≠ 0 := fun p hp => (Nat.prime_of_mem_primesLE hp).ne_zero
  obtain ⟨n,hn⟩ := Nat.chineseRemainderOfFinset r id t ht
    (fun _ hp _ hq hne => (Nat.coprime_primes (Nat.prime_of_mem_primesLE hp)
      (Nat.prime_of_mem_primesLE hq)).mpr hne)
  refine ⟨n, ?_, eq_empty_iff_forall_notMem.mpr ?_⟩
  · have hn2 : n % 2 = r 2 % 2 := hn 2 (Nat.mem_primesLE.mpr ⟨by norm_num,Nat.prime_two⟩)
    rw [hr 2 (by norm_num)] at hn2
    exact Nat.even_iff.mpr hn2
  · intro c hc
    obtain ⟨ha,hb⟩ := mem_filter.mp hc
    apply eq_empty_iff_forall_notMem.mp he c
    refine mem_filter.mpr ⟨ha,fun p hp => ?_⟩
    have hle : p ∈ Nat.primesLE (cutoff 100) :=
      Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans
        (by norm_num [cutoff]), Nat.prime_of_mem_primesLE hp⟩
    have heq : n % p = r p % p := hn p hp
    rw [← heq]
    exact hb p hle

#print axioms block_iff
#print axioms no_size_cover
end Josephus

open Finset
namespace Josephus

theorem label_injective : Function.Injective label := by
  intro i j h
  have ht := congrArg Nat.primeCounting' h
  simp only [label, Nat.primeCounting'_nth_eq] at ht
  omega

theorem window (h : Frozen) (N : ℕ) (hN : 262144 ≤ N) :
    ∃ u v : ℕ, Nat.Prime u ∧ Nat.Prime v ∧ u ≠ v ∧
      u < N ∧ v < N ∧ N ≤ u + bound (Nat.log 2 N) + 1 ∧
      N ≤ v + bound (Nat.log 2 N) + 1 := by
  let n := N / 2 + N / 2
  have hn : 262144 ≤ n := by unfold n; omega
  have hle : n ≤ N := by unfold n; omega
  have hle' : N ≤ n + 1 := by unfold n; omega
  have hh := reduction.mp h n hn ⟨N/2,rfl⟩
  have hk : 18 ≤ Nat.log 2 n := Nat.le_log_of_pow_le Nat.one_lt_two hn
  let m := (Nat.log 2 n)^3
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < (wins n m).card by unfold m; omega)
  obtain ⟨hp,hq⟩ := (mem_filter.mp hc).2
  obtain ⟨h0,h1,hne⟩ := positions c m (cubic hn)
  have hk' := Nat.log_mono_right (b := 2) hle
  have hb : bound (Nat.log 2 n) ≤ bound (Nat.log 2 N) :=
    Nat.add_le_add_right (Nat.mul_le_mul (Nat.pow_le_pow_left hk' 3)
      (Nat.clog_mono_right _ (Nat.pow_le_pow_left hk' 4))) _
  have hu := (label_le hk h0).trans hb
  have hv := (label_le hk h1).trans hb
  have ha := (mem_Ico.mp (mem_filter.mp (label_mem hn h0)).1)
  have hd := (mem_Ico.mp (mem_filter.mp (label_mem hn h1)).1)
  have hdiff := label_injective.ne hne
  refine ⟨_,_,hp,hq,?_⟩
  unfold residual
  omega

#print axioms window
end Josephus

open Finset
namespace Josephus

noncomputable def primorial (t : ℕ) := ∏ i ∈ range (t+1), Nat.nth Nat.Prime i

/-- Within the correct block, a prescribed small list of steps can be defeated
    simultaneously. The adversarial n depends on the list. -/
theorem defeat_list {k t : ℕ} (hk : 18 ≤ k) (ht : t ≤ k^3)
    (hprod : primorial t ≤ 2^k) (e : ℕ → ℕ) :
    ∃ n : ℕ, 2^k ≤ n ∧ n < 2^(k+1) ∧ Even n ∧
      ∀ i < t, ¬ (residual n (k^3) (e i) 0).Prime := by
  let p := Nat.nth Nat.Prime
  let target := fun i : ℕ => if i = 0 then 0 else label (pos (e (i-1)) 0 (k^3))
  let b := 2^k
  let a := fun i => p i * b - b + target i
  let s := range (t+1)
  have hp (i : ℕ) : (p i).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
  have hnz : ∀ i ∈ s, p i ≠ 0 := fun i _ => (hp i).ne_zero
  have hcop : Set.Pairwise (↑s : Set ℕ) (fun i j => (p i).Coprime (p j)) :=
    fun i _ j _ hij => (Nat.coprime_primes (hp i) (hp j)).mpr
      ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective.ne hij)
  let u := Nat.chineseRemainderOfFinset a p s hnz hcop
  have hu : u.val < b :=
    (Nat.chineseRemainderOfFinset_lt_prod a p hnz hcop).trans_le hprod
  let n := b + u.val
  have ha : 2^k ≤ n := Nat.le_add_right _ _
  have hb : n < 2^(k+1) := by
    rw [pow_succ]
    change b + u.val < b*2
    omega
  have he (i : ℕ) (hi : i ≤ t) : n ≡ target i [MOD p i] := by
    have hmod := (u.property i (mem_range.mpr (Nat.lt_succ_of_le hi))).add_left b
    have hge : b ≤ p i * b := Nat.le_mul_of_pos_left b (hp i).pos
    change b + u.val ≡ b + (p i * b - b + target i) [MOD p i] at hmod
    rw [← add_assoc, Nat.add_sub_of_le hge] at hmod
    exact hmod.trans (Nat.add_modEq_right_iff.mpr (dvd_mul_right _ _))
  refine ⟨n,ha,hb,?_,?_⟩
  · have hm := he 0 (Nat.zero_le _)
    simp only [p,Nat.nth_prime_zero_eq_two,target,ite_true] at hm
    exact even_iff_two_dvd.mpr (Nat.modEq_zero_iff_dvd.mp hm)
  intro i hi hprime
  have hn : 262144 ≤ n := (Nat.pow_le_pow_right (by decide : 0 < 2) hk).trans ha
  have hm : k^3 = (Nat.log 2 n)^3 := by rw [Nat.log_eq_of_pow_le_of_lt_pow ha hb]
  obtain ⟨hl,_,hx⟩ := residual_bounds (c := e i) hn hm (by decide : 0 ≤ 1)
  have hmod : label (pos (e i) 0 (k^3)) ≡ n [MOD label i] := by
    simpa only [target, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, label, p]
      using (he (i+1) hi).symm
  have hd : label i ∣ residual n (k^3) (e i) 0 := by
    unfold residual at hx
    exact (Nat.modEq_iff_dvd' (by omega)).mp hmod
  have hm1 : 1 < label i := (hp (i+1)).one_lt
  have hm2 := (label_le hk (hi.trans_le ht)).trans_lt (limit _ hk).2.1
  have := (growth _ hk).trans ha
  have := (Nat.dvd_prime hprime).mp hd
  omega

theorem defeat_set {k : ℕ} (hk : 18 ≤ k) (C : Finset ℕ)
    (ht : C.card ≤ k^3) (hprod : primorial C.card ≤ 2^k) :
    ∃ n : ℕ, 2^k ≤ n ∧ n < 2^(k+1) ∧ Even n ∧ Disjoint C (wins n (k^3)) := by
  let f := C.orderIsoOfFin rfl
  let e := fun i : ℕ => if h : i < C.card then (f ⟨i,h⟩).val else 0
  obtain ⟨n,ha,hb,he,hu⟩ := defeat_list hk ht hprod e
  refine ⟨n,ha,hb,he,Finset.disjoint_left.mpr ?_⟩
  intro c hc hw
  let i := f.symm ⟨c,hc⟩
  have eq : e i.val = c := by
    simp only [e, dite_eq_left i.isLt, Fin.eta]
    exact congrArg Subtype.val (f.apply_symm_apply ⟨c,hc⟩)
  have hh := hu i.val i.isLt
  rw [eq] at hh
  exact hh (mem_filter.mp hw).2.1

/-- A single fixed list valid throughout the block needs t extra steps. -/
theorem list_minimum {k t : ℕ} (hk : 18 ≤ k) (C : Finset ℕ)
    (ht : t ≤ k/3) (hprod : primorial t ≤ 2^k)
    (hall : ∀ n : ℕ, 2^k ≤ n → n < 2^(k+1) → Even n →
      k/3 ≤ (C ∩ wins n (k^3)).card) : t + k/3 ≤ C.card := by
  have he : Even (2^k : ℕ) := Even.pow_of_ne_zero (by decide : Even (2:ℕ)) (by omega)
  have hc := hall _ le_rfl (Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self k)) he
  have htc := ht.trans (hc.trans (card_le_card inter_subset_left))
  obtain ⟨D,hs,hd⟩ := exists_subset_card_eq htc
  have htk : D.card ≤ k^3 := by
    have h : k ≤ k^3 := Nat.le_self_pow (by decide) _
    omega
  obtain ⟨n,ha,hb,hev,hdis⟩ := defeat_set hk D htk (hd.symm ▸ hprod)
  have hsub : C ∩ wins n (k^3) ⊆ C \ D := by
    intro c h
    obtain ⟨hl,hr⟩ := mem_inter.mp h
    exact mem_sdiff.mpr ⟨hl,fun hdc => Finset.disjoint_left.mp hdis hdc hr⟩
  have hh := (hall n ha hb hev).trans (card_le_card hsub)
  rw [card_sdiff_of_subset hs,hd] at hh
  omega

theorem five_extra {k : ℕ} (hk : 18 ≤ k) (C : Finset ℕ)
    (hall : ∀ n : ℕ, 2^k ≤ n → n < 2^(k+1) → Even n →
      k/3 ≤ (C ∩ wins n (k^3)).card) : 5 + k/3 ≤ C.card := by
  have h13 : Nat.nth Nat.Prime 5 = 13 := by
    have h := Nat.nth_count (by norm_num : Nat.Prime 13)
    rw [show Nat.count Nat.Prime 13 = 5 by decide] at h
    exact h
  have hp : primorial 5 = 30030 := by
    norm_num [primorial,prod_range_succ,h13]
  apply list_minimum hk C (by omega) _ hall
  rw [hp]
  exact le_trans (by decide : 30030 ≤ (2:ℕ)^18) (Nat.pow_le_pow_right (by decide) hk)

#print axioms defeat_set
#print axioms five_extra
end Josephus

open Finset
namespace Josephus

/-- All edge sets are indexed by steps, preserving parallel edges. -/
def induced (m : ℕ) (A : Finset ℕ) :=
  (Icc 1 m).filter fun c => pos c 0 m ∈ A ∧ pos c 1 m ∈ A

noncomputable def chosen (n m : ℕ) :=
  (range m).filter fun j => (n - label j).Prime

noncomputable def allowed (n m z : ℕ) :=
  (range m).filter fun j => ∀ p ∈ Nat.primesLE z, label j % p ≠ n % p

theorem wins_induced (n : ℕ) {m : ℕ} (hm : 2 ≤ m) :
    wins n m = induced m (chosen n m) := by
  ext c
  obtain ⟨ha,hb,_⟩ := positions c m hm
  simp only [wins, induced, chosen, mem_filter, mem_range, ha, hb, true_and]
  rfl

theorem allowed_induced (n z : ℕ) {m : ℕ} (hm : 2 ≤ m) :
    survives m z (fun _ => n) = induced m (allowed n m z) := by
  ext c
  obtain ⟨ha,hb,_⟩ := positions c m hm
  simp only [survives, induced, allowed, mem_filter, mem_range, ha, hb, true_and, forall_and]

theorem induced_mono (m : ℕ) {A B : Finset ℕ} (h : A ⊆ B) :
    induced m A ⊆ induced m B := by
  intro c hc
  obtain ⟨hi,hu,hv⟩ := mem_filter.mp hc
  exact mem_filter.mpr ⟨hi,h hu,h hv⟩

/-- Removing just one endpoint per induced edge always leaves an independent set.
    Equivalently, any upper bound on the size of that independent set gives an
    induced-edge lower bound. -/
theorem delete_left (m : ℕ) (A : Finset ℕ) :
    ∃ I ⊆ A, induced m I = ∅ ∧ A.card ≤ I.card + (induced m A).card := by
  let T := (induced m A).image fun c => pos c 0 m
  refine ⟨A \ T, sdiff_subset, eq_empty_iff_forall_notMem.mpr ?_, ?_⟩
  · intro c hc
    have hb := induced_mono m (show A \ T ⊆ A from sdiff_subset) hc
    exact (mem_sdiff.mp (mem_filter.mp hc).2.1).2 (mem_image.mpr ⟨c,hb,rfl⟩)
  · have ht : T.card ≤ (induced m A).card := card_image_le
    exact card_le_card_sdiff_add_card.trans (Nat.add_le_add_left ht _)

theorem independent_bound {m : ℕ} (hm : 2 ≤ m) (A : Finset ℕ) :
    ∃ I ⊆ A, induced m I = ∅ ∧ 2*A.card ≤ 3*I.card + (induced m A).card := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases hz : induced m A = ∅
    · exact ⟨A,Subset.rfl,hz,by omega⟩
    obtain ⟨c,hc⟩ := nonempty_iff_ne_empty.mpr hz
    obtain ⟨_,hx,hy⟩ := mem_filter.mp hc
    let x := pos c 0 m
    let y := pos c 1 m
    have hne : x ≠ y := (positions c m hm).2.2
    let B := A.erase x
    have hBA : B ⊂ A := erase_ssubset hx
    have hn : c ∉ induced m B := fun h => (mem_erase.mp (mem_filter.mp h).2.1).1 rfl
    have hsub : induced m B ⊆ (induced m A).erase c := by
      intro d hd
      exact mem_erase.mpr ⟨by rintro rfl; contradiction,induced_mono m hBA.1 hd⟩
    have hab : B.card + 1 = A.card := card_erase_add_one hx
    have hec := card_erase_add_one hc
    by_cases hlarge : 2 + (induced m B).card ≤ (induced m A).card
    · obtain ⟨I,hI,hzI,hsize⟩ := ih B hBA
      exact ⟨I,hI.trans hBA.1,hzI,by omega⟩
    have heq : induced m B = (induced m A).erase c :=
      eq_of_subset_of_card_le hsub (by omega)
    have hyb : y ∈ B := mem_erase.mpr ⟨hne.symm,hy⟩
    let D := B.erase y
    have hDB : D ⊂ B := erase_ssubset hyb
    have hDA : D ⊂ A := ssubset_trans hDB hBA
    obtain ⟨I,hI,hzI,hsize⟩ := ih D hDA
    have hxa : x ∈ A := hx
    have hxi : x ∉ I := fun h => (mem_erase.mp (hDB.1 (hI h))).1 rfl
    have hyi : y ∉ I := fun h => (mem_erase.mp (hI h)).1 rfl
    have hj : insert x I ⊆ A := insert_subset hxa (hI.trans hDA.1)
    refine ⟨insert x I,hj,eq_empty_iff_forall_notMem.mpr ?_,?_⟩
    · intro d hd
      have had := induced_mono m hj hd
      have hdc : d ≠ c := by
        rintro rfl
        exact (mem_insert.mp (mem_filter.mp hd).2.2).elim hne.symm hyi
      have hbd : d ∈ induced m B := heq.symm ▸ mem_erase.mpr ⟨hdc,had⟩
      obtain ⟨_,h1,h2⟩ := mem_filter.mp hbd
      obtain ⟨h0,h3,h4⟩ := mem_filter.mp hd
      have hi : d ∈ induced m I := mem_filter.mpr
        ⟨h0,(mem_insert.mp h3).resolve_left (mem_erase.mp h1).1,
          (mem_insert.mp h4).resolve_left (mem_erase.mp h2).1⟩
      simp [hzI] at hi
    · have hdb : D.card + 1 = B.card := card_erase_add_one hyb
      have hle := card_le_card (induced_mono m hDB.1)
      have hle' := card_le_card hsub
      rw [card_insert_of_notMem hxi]
      omega

theorem large_independent {m : ℕ} (hm : 2 ≤ m) :
    ∃ I ⊆ range m, induced m I = ∅ ∧ m ≤ 3 * I.card := by
  obtain ⟨I,hi,he,hb⟩ := independent_bound hm (range m)
  have hle : (induced m (range m)).card ≤ m := by
    simpa using card_le_card (show induced m (range m) ⊆ Icc 1 m from filter_subset _ _)
  rw [card_range] at hb
  exact ⟨I,hi,he,by omega⟩

def degree (m : ℕ) (F : Finset ℕ) (v : ℕ) :=
  (F.filter (fun c => pos c 0 m = v)).card +
  (F.filter (fun c => pos c 1 m = v)).card

theorem incidence (m : ℕ) (F A : Finset ℕ) :
    ∑ v ∈ A, degree m F v =
      (F.filter (fun c => pos c 0 m ∈ A)).card + (F.filter (fun c => pos c 1 m ∈ A)).card := by
  unfold degree
  rw [sum_add_distrib, sum_card_fiberwise_eq_card_filter F A (fun c => pos c 0 m),
      sum_card_fiberwise_eq_card_filter F A (fun c => pos c 1 m)]

theorem handshake {m : ℕ} (hm : 2 ≤ m) :
    ∑ v ∈ range m, degree m (Icc 1 m) v = 2*m := by
  rw [incidence, filter_true_of_mem (fun c _ => mem_range.mpr (positions c m hm).1),
    filter_true_of_mem (fun c _ => mem_range.mpr (positions c m hm).2.1)]
  simp [two_mul]

theorem incidence_bound {m : ℕ} (F U A : Finset ℕ) (hf : F ⊆ induced m U) :
    F.card ≤ (F ∩ induced m A).card + ∑ v ∈ U \ A, degree m F v := by
  rw [incidence]
  let L := F.filter (fun c => pos c 0 m ∈ U \ A)
  let R := F.filter (fun c => pos c 1 m ∈ U \ A)
  have hs : F ⊆ (F ∩ induced m A) ∪ (L ∪ R) := by
    intro c hc
    obtain ⟨hi,hu,hv⟩ := mem_filter.mp (hf hc)
    by_cases h0 : pos c 0 m ∈ A
    · by_cases h1 : pos c 1 m ∈ A
      · exact mem_union_left _ (mem_inter.mpr ⟨hc,mem_filter.mpr ⟨hi,h0,h1⟩⟩)
      · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hc,mem_sdiff.mpr ⟨hv,h1⟩⟩))
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hc,mem_sdiff.mpr ⟨hu,h0⟩⟩))
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le L R) _))

#print axioms handshake
#print axioms incidence_bound
#print axioms wins_induced
#print axioms allowed_induced
#print axioms delete_left
#print axioms large_independent
end Josephus

open Finset
namespace Josephus

def support (m : ℕ) (F : Finset ℕ) :=
  (F.image (fun c => pos c 0 m)) ∪ (F.image (fun c => pos c 1 m))

def IsMatching (m : ℕ) (F : Finset ℕ) : Prop := ∀ v, degree m F v ≤ 1

theorem support_in {m : ℕ} {U F : Finset ℕ} (hf : F ⊆ induced m U) :
    support m F ⊆ U := by
  intro v hv
  rcases mem_union.mp hv with h | h
  · obtain ⟨c,hc,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp (hf hc)).2.1
  · obtain ⟨c,hc,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp (hf hc)).2.2

theorem matching_bound {m : ℕ} {F : Finset ℕ} (A : Finset ℕ)
    (hf : F ⊆ Icc 1 m) (hmat : IsMatching m F) :
    F.card ≤ (F ∩ induced m A).card + (support m F \ A).card := by
  have hsub : F ⊆ induced m (support m F) := by
    intro c hc
    exact mem_filter.mpr ⟨hf hc, mem_union_left _ (mem_image.mpr ⟨c,hc,rfl⟩),
      mem_union_right _ (mem_image.mpr ⟨c,hc,rfl⟩)⟩
  have ht := incidence_bound F (support m F) A hsub
  apply ht.trans
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _v ∈ support m F \ A, 1 := sum_le_sum fun v _ => hmat v
    _ = _ := by simp

/-- A one-vertex modular test, with the common n and the square restriction. -/
noncomputable def struck (n : ℕ) (V : Finset ℕ) (p : ℕ) :=
  V.filter fun v => label v % p = n % p ∧ p^2 ≤ n - label v

noncomputable def toll (n z y : ℕ) (V : Finset ℕ) :=
  ∑ p ∈ medium z y, (struck n V p).card

theorem vertex_toll {n m z y : ℕ} {V : Finset ℕ} (hn : 262144 ≤ n)
    (hm : m = (Nat.log 2 n)^3) (hy : n ≤ y^2) (hv : V ⊆ allowed n m z) :
    (V \ chosen n m).card ≤ toll n z y V := by
  have hs : V \ chosen n m ⊆ (medium z y).biUnion (struck n V) := by
    intro v h
    obtain ⟨hV,hbad⟩ := mem_sdiff.mp h
    obtain ⟨hi,hsmall⟩ := mem_filter.mp (hv hV)
    have hj := (mem_range.mp hi).trans_eq hm
    have hk := Nat.le_log_of_pow_le Nat.one_lt_two (show 2^18 ≤ n from hn)
    have hl := (label_le hk hj).trans_lt (limit _ hk).2.1
    have hu := (growth _ hk).trans (Nat.pow_log_le_self 2 (by omega : n ≠ 0))
    have h2 : 2 ≤ n - label v := by omega
    have hc : ¬ (n - label v).Prime := fun hp => hbad (mem_filter.mpr ⟨hi,hp⟩)
    let p := (n - label v).minFac
    have hp : p.Prime := Nat.minFac_prime (by omega : n - label v ≠ 1)
    have he : label v % p = n % p :=
      (Nat.modEq_iff_dvd' (by omega : label v ≤ n)).mpr (Nat.minFac_dvd _)
    have hz : z < p := by
      by_contra! hle
      exact hsmall p (Nat.mem_primesLE.mpr ⟨hle,hp⟩) he
    have hs : p^2 ≤ n - label v := Nat.minFac_sq_le_self (by omega) hc
    have hpY : p ≤ y := by
      by_contra! hlt
      have ht := Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)
      omega
    exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hz,hpY⟩,hp⟩,
      mem_filter.mpr ⟨hV,he,hs⟩⟩
  exact (card_le_card hs).trans card_biUnion_le

theorem layer_bound {n m z y : ℕ} (hn : 262144 ≤ n)
    (hm : m = (Nat.log 2 n)^3) (hy : n ≤ y^2)
    (T : Finset ℕ) (F : ℕ → Finset ℕ)
    (hd : (↑T : Set ℕ).PairwiseDisjoint F)
    (hf : ∀ i ∈ T, F i ⊆ induced m (allowed n m z))
    (hmat : ∀ i ∈ T, IsMatching m (F i)) :
    (∑ i ∈ T, ((F i).card - toll n z y (support m (F i)))) ≤ (wins n m).card := by
  rw [wins_induced n (show 2 ≤ m by rw [hm]; exact cubic hn)]
  let good := fun i => F i ∩ induced m (chosen n m)
  have hgd : (↑T : Set ℕ).PairwiseDisjoint good :=
    hd.mono_on (fun _ _ => inter_subset_left)
  have hs : T.biUnion good ⊆ induced m (chosen n m) := by
    intro c hc
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hc
    exact (mem_inter.mp hi).2
  apply le_trans _ (card_le_card hs)
  rw [card_biUnion hgd]
  apply sum_le_sum
  intro i hi
  have h1 := matching_bound (chosen n m) ((hf i hi).trans (filter_subset _ _)) (hmat i hi)
  have h2 := vertex_toll hn hm hy (support_in (hf i hi))
  change (F i).card - toll n z y (support m (F i)) ≤ (F i ∩ induced m (chosen n m)).card
  omega

#print axioms matching_bound
#print axioms vertex_toll
#print axioms layer_bound
end Josephus

open Finset

namespace Josephus

theorem one_layer {n m z y : ℕ} (hn : 262144 ≤ n)
    (hm : m = (Nat.log 2 n)^3) (hy : n ≤ y^2)
    {F : Finset ℕ} (hf : F ⊆ induced m (allowed n m z)) (hmat : IsMatching m F) :
    F.card ≤ (wins n m).card + toll n z y (support m F) := by
  have h1 := matching_bound (chosen n m) (hf.trans (filter_subset _ _)) hmat
  have h2 := vertex_toll hn hm hy (support_in hf)
  rw [wins_induced n (show 2 ≤ m by rw [hm]; exact cubic hn)]
  exact h1.trans (Nat.add_le_add (card_le_card inter_subset_right) h2)

/-- A sufficient aggregate criterion on any class of candidate inputs.
    F may depend on n and on the small-prime sieve. -/
theorem moment_class {k z y g r : ℕ} (hk : 18 ≤ k)
    (X : Finset ℕ) (F : ℕ → Finset ℕ)
    (hblock : ∀ n ∈ X, 2^k ≤ n ∧ n < 2^(k+1))
    (hy : 2^(k+1) ≤ y^2)
    (hf : ∀ n ∈ X, F n ⊆ induced (k^3) (allowed n (k^3) z))
    (hmat : ∀ n ∈ X, IsMatching (k^3) (F n))
    (hg : ∀ n ∈ X, g ≤ (F n).card)
    (hmoment : (∑ n ∈ X, Nat.choose (toll n z y (support (k^3) (F n))) r) <
      Nat.choose (g+1-k/3) r) :
    ∀ n ∈ X, k/3 ≤ (wins n (k^3)).card := by
  intro n hn
  obtain ⟨ha,hb⟩ := hblock n hn
  have hsize : 262144 ≤ n := (Nat.pow_le_pow_right (by decide : 0 < 2) hk).trans ha
  have hlog := Nat.log_eq_of_pow_le_of_lt_pow ha hb
  have hh := one_layer hsize (by rw [hlog]) (hb.le.trans hy) (hf n hn) (hmat n hn)
  have hg' := hg n hn
  by_contra! h
  have hhigh : g+1-k/3 ≤ toll n z y (support (k^3) (F n)) := by omega
  have hsingle : Nat.choose (toll n z y (support (k^3) (F n))) r ≤
      ∑ a ∈ X, Nat.choose (toll a z y (support (k^3) (F a))) r :=
    single_le_sum (f := fun a => Nat.choose (toll a z y (support (k^3) (F a))) r)
      (fun _ _ => Nat.zero_le _) hn
  exact hmoment.not_ge ((Nat.choose_le_choose r hhigh).trans hsingle)

/-- A given triple of distinct medium primes with fixed labels can contribute
    at only one n in a block of width at most z^3. Repeated moduli are excluded. -/
theorem triple_pin {k z n n' p q r a b c : ℕ}
    (hn : 2^k ≤ n ∧ n < 2^(k+1)) (hn' : 2^k ≤ n' ∧ n' < 2^(k+1))
    (hw : 2^k ≤ z^3)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hzp : z < p) (hzq : z < q) (hzr : z < r)
    (ha : n % p = a % p ∧ n' % p = a % p)
    (hb : n % q = b % q ∧ n' % q = b % q)
    (hc : n % r = c % r ∧ n' % r = c % r) : n = n' := by
  have hpq' := (Nat.coprime_primes hp hq).mpr hpq
  have hm : (p*q).Coprime r := Nat.coprime_mul_iff_left.mpr
    ⟨(Nat.coprime_primes hp hr).mpr hpr,(Nat.coprime_primes hq hr).mpr hqr⟩
  have h1 : n ≡ n' [MOD p*q] := (Nat.modEq_and_modEq_iff_modEq_mul hpq').mp
    ⟨ha.1.trans ha.2.symm,hb.1.trans hb.2.symm⟩
  have h2 : n ≡ n' [MOD p*q*r] := (Nat.modEq_and_modEq_iff_modEq_mul hm).mp
    ⟨h1,hc.1.trans hc.2.symm⟩
  have h3 := Nat.mul_le_mul (Nat.mul_le_mul hzp.le hzq.le) hzr.le
  rw [show z*z*z = z^3 by ring] at h3
  rw [pow_succ] at hn hn'
  apply h2.eq_of_abs_lt
  rw [abs_lt]
  constructor <;> omega

#print axioms moment_class
#print axioms triple_pin
end Josephus

open Finset
namespace Josephus

noncomputable def flags (n z y : ℕ) (V : Finset ℕ) :=
  (medium z y).biUnion fun p => (struck n V p).image (fun v => (p,v))

theorem flag_iff {n z y : ℕ} {V : Finset ℕ} {u : ℕ × ℕ} :
    u ∈ flags n z y V ↔ u.1 ∈ medium z y ∧ u.2 ∈ struck n V u.1 := by
  rcases u with ⟨p,v⟩
  simp [flags]

theorem flag_card (n z y : ℕ) (V : Finset ℕ) :
    (flags n z y V).card = toll n z y V := by
  let G := fun p => (struck n V p).image (fun v => (p,v))
  have hd : (↑(medium z y) : Set ℕ).PairwiseDisjoint G := by
    intro p _ q _ h
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨v,_,rfl⟩ := mem_image.mp hx
    obtain ⟨w,_,he⟩ := mem_image.mp hy
    exact h (congrArg Prod.fst he.symm)
  unfold flags toll
  rw [card_biUnion hd]
  apply sum_congr rfl
  intro p _
  exact card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)

theorem flag_injective {k n z y : ℕ} {V : Finset ℕ}
    (hk : 18 ≤ k) (hz : bound k ≤ z) (hv : V ⊆ range (k^3)) :
    Set.InjOn Prod.fst (↑(flags n z y V) : Set (ℕ × ℕ)) := by
  intro a ha b hb he
  obtain ⟨hpa,hva⟩ := flag_iff.mp ha
  obtain ⟨hpb,hvb⟩ := flag_iff.mp hb
  obtain ⟨hai,hae,_⟩ := mem_filter.mp hva
  obtain ⟨hbi,hbe,_⟩ := mem_filter.mp hvb
  have hl := hz.trans_lt (mem_Ioc.mp (mem_filter.mp hpa).1).1
  have h1 := (label_le hk (mem_range.mp (hv hai))).trans_lt hl
  have h2 := (label_le hk (mem_range.mp (hv hbi))).trans_lt hl
  rw [← he] at hbe
  have heq : label a.2 ≡ label b.2 [MOD a.1] := hae.trans hbe.symm
  exact Prod.ext he (label_injective (heq.eq_of_lt_of_lt h1 h2))

/-- High-order flags identify their input uniquely, so there is no multiplicity
    factor for a realized pattern in the common-residue interval. -/
theorem pattern_pin {k z y n n' : ℕ} {V V' : Finset ℕ} {S : Finset (ℕ × ℕ)}
    (hk : 18 ≤ k) (hz : bound k ≤ z) (hw : 2^k ≤ z^3)
    (hn : 2^k ≤ n ∧ n < 2^(k+1)) (hn' : 2^k ≤ n' ∧ n' < 2^(k+1))
    (hv : V ⊆ range (k^3)) (hs : 2 < S.card)
    (ha : S ⊆ flags n z y V) (hb : S ⊆ flags n' z y V') : n = n' := by
  obtain ⟨a,b,c,hia,hib,hic,hab,hac,hbc⟩ := two_lt_card_iff.mp hs
  have hi := flag_injective (n := n) (y := y) hk hz hv
  have aux (u : ℕ × ℕ) (hu : u ∈ S) :
      u.1.Prime ∧ z < u.1 ∧ n % u.1 = label u.2 % u.1 ∧ n' % u.1 = label u.2 % u.1 := by
    obtain ⟨hp,hi⟩ := flag_iff.mp (ha hu)
    have hj := (flag_iff.mp (hb hu)).2
    exact ⟨(mem_filter.mp hp).2,(mem_Ioc.mp (mem_filter.mp hp).1).1,
      (mem_filter.mp hi).2.1.symm,(mem_filter.mp hj).2.1.symm⟩
  obtain ⟨hp,hzp,h1⟩ := aux a hia
  obtain ⟨hq,hzq,h2⟩ := aux b hib
  obtain ⟨hr,hzr,h3⟩ := aux c hic
  exact triple_pin hn hn' hw hp hq hr
    (fun h => hab (hi (ha hia) (ha hib) h))
    (fun h => hac (hi (ha hia) (ha hic) h))
    (fun h => hbc (hi (ha hib) (ha hic) h))
    hzp hzq hzr h1 h2 h3

theorem pattern_count {k z y r : ℕ} (X : Finset ℕ) (V : ℕ → Finset ℕ)
    (hk : 18 ≤ k) (hz : bound k ≤ z) (hw : 2^k ≤ z^3) (hr : 3 ≤ r)
    (hn : ∀ n ∈ X, 2^k ≤ n ∧ n < 2^(k+1))
    (hv : ∀ n ∈ X, V n ⊆ range (k^3)) :
    (X.biUnion (fun n => (flags n z y (V n)).powersetCard r)).card =
      ∑ n ∈ X, Nat.choose (toll n z y (V n)) r := by
  let G := fun n => (flags n z y (V n)).powersetCard r
  have hd : (↑X : Set ℕ).PairwiseDisjoint G := by
    intro n h n' h' hne
    apply Finset.disjoint_left.mpr
    intro S hs hs'
    obtain ⟨ha,hsize⟩ := mem_powersetCard.mp hs
    exact hne (pattern_pin hk hz hw (hn n h) (hn n' h') (hv n h)
      (by omega : 2 < S.card) ha (mem_powersetCard.mp hs').1)
  rw [card_biUnion hd]
  simp only [G,card_powersetCard,flag_card]

def preCut (k : ℕ) := 2^((2*(k+1)+4)/5)

theorem preCut_range {k : ℕ} (hk : 64 ≤ k) :
    bound k ≤ preCut k ∧ 2^(k+1) ≤ preCut k ^ 3 ∧ preCut k < cutoff k := by
  have h : k^20 ≤ (2:ℕ)^(2*k) := by
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have hs : (k+1)^20 ≤ k^20*4 := by
        obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hk
        rw [ha]
        ring_nf
        omega
      rw [mul_add, mul_one, pow_add]
      exact hs.trans (Nat.mul_le_mul_right 4 ih)
  have hu : k^4 ≤ preCut k := by
    by_contra! hlt
    have hp := Nat.pow_lt_pow_left hlt (by decide : 5 ≠ 0)
    unfold preCut at hp
    rw [← pow_mul, ← pow_mul] at hp
    have he : (2:ℕ)^(2*k) ≤ 2^((2*(k+1)+4)/5*5) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    exact hp.not_ge (h.trans he)
  refine ⟨(limit k (by omega)).2.1.le.trans hu,?_,?_⟩
  · unfold preCut
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · exact Nat.pow_lt_pow_right Nat.one_lt_two
      (by omega : (2*(k+1)+4)/5 < (k+2)/2)

/-- The remaining uniform estimate is a bound on the number of *realizable*
    patterns, not on independent choices of residues at separate primes. -/
theorem pattern_certificate {k g r : ℕ} (hk : 64 ≤ k) (hr : 3 ≤ r)
    (X : Finset ℕ) (F : ℕ → Finset ℕ)
    (hblock : ∀ n ∈ X, 2^k ≤ n ∧ n < 2^(k+1))
    (hf : ∀ n ∈ X, F n ⊆ induced (k^3) (allowed n (k^3) (preCut k)))
    (hmat : ∀ n ∈ X, IsMatching (k^3) (F n))
    (hg : ∀ n ∈ X, g ≤ (F n).card)
    (hpatterns : (X.biUnion (fun n =>
       (flags n (preCut k) (cutoff k) (support (k^3) (F n))).powersetCard r)).card <
       Nat.choose (g+1-k/3) r) :
    ∀ n ∈ X, k/3 ≤ (wins n (k^3)).card := by
  obtain ⟨hz,hw,_⟩ := preCut_range hk
  have hv : ∀ n ∈ X, support (k^3) (F n) ⊆ range (k^3) :=
    fun n hn => (support_in (hf n hn)).trans (filter_subset _ _)
  have hy : 2^(k+1) ≤ cutoff k ^ 2 := by
    unfold cutoff
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hk' : 18 ≤ k := by omega
  have ht : 2^k ≤ preCut k ^ 3 :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ k)).trans hw
  rw [pattern_count X (fun n => support (k^3) (F n)) hk' hz ht hr hblock hv] at hpatterns
  exact moment_class hk' X F hblock hy hf hmat hg hpatterns

#print axioms pattern_count
#print axioms pattern_certificate
end Josephus

open Finset
namespace Josephus

/-- Local failure threshold is b. Taking min handles an empty or tiny matching:
    at b=0 this contributes 1, so the sum condition cannot hide such an input. -/
def risk (r t b : ℕ) : ℚ :=
  (Nat.choose t (min r b) : ℚ) / (Nat.choose b (min r b) : ℚ)

theorem risk_nonneg (r t b : ℕ) : 0 ≤ risk r t b := by
  unfold risk
  positivity

theorem risk_ge {r t b : ℕ} (h : b ≤ t) : 1 ≤ risk r t b := by
  have hn := Nat.choose_pos (min_le_right r b)
  rw [risk,one_le_div (by exact_mod_cast hn)]
  exact_mod_cast Nat.choose_le_choose (min r b) h

theorem risk_control {X : Finset ℕ} {r : ℕ} {T B : ℕ → ℕ}
    (hs : (∑ n ∈ X, risk r (T n) (B n)) < 1) :
    ∀ n ∈ X, T n < B n := by
  intro n hn
  by_contra! h
  exact hs.not_ge ((risk_ge h).trans (single_le_sum
    (f := fun i => risk r (T i) (B i)) (fun _ _ => risk_nonneg _ _ _) hn))

/-- Attach the unique realizing input to each unordered triple. Only used for
    triples which actually occur. -/
noncomputable def owner (X : Finset ℕ) (G : ℕ → Finset (Finset (ℕ × ℕ)))
    (S : Finset (ℕ × ℕ)) := ((X.filter (fun n => S ∈ G n)).sum id)

theorem owner_at {X : Finset ℕ} {G : ℕ → Finset (Finset (ℕ × ℕ))}
    (hd : (↑X : Set ℕ).PairwiseDisjoint G) {n : ℕ} (hn : n ∈ X)
    {S : Finset (ℕ × ℕ)} (hs : S ∈ G n) : owner X G S = n := by
  have he : X.filter (fun a => S ∈ G a) = {n} := by
    ext a
    rw [mem_filter,mem_singleton]
    constructor
    · rintro ⟨ha,hsa⟩
      by_contra hne
      exact disjoint_left.mp (hd ha hn hne) hsa hs
    · rintro rfl
      exact ⟨hn,hs⟩
  simp [owner,he]

/-- Symmetrizing over all triples avoids sorting. Each r-subset is then counted
    choose(r,3) times. The remaining count is still a function of the exact toll. -/
theorem weighted_triples {k z y r : ℕ} (X : Finset ℕ) (V : ℕ → Finset ℕ)
    (w : ℕ → ℚ) (hk : 18 ≤ k) (hz : bound k ≤ z) (hw : 2^k ≤ z^3) (hr : 3 ≤ r)
    (hn : ∀ n ∈ X, 2^k ≤ n ∧ n < 2^(k+1))
    (hv : ∀ n ∈ X, V n ⊆ range (k^3)) :
    let G := fun n => (flags n z y (V n)).powersetCard 3
    let T := fun n => toll n z y (V n)
    (∑ S ∈ X.biUnion G, w (owner X G S) *
      (Nat.choose (T (owner X G S) - 3) (r-3) : ℚ)) =
      (∑ n ∈ X, w n * (Nat.choose (T n) r : ℚ)) * Nat.choose r 3 := by
  intro G T
  have hd : (↑X : Set ℕ).PairwiseDisjoint G := by
    intro n h n' h' hne
    apply Finset.disjoint_left.mpr
    intro S hs hs'
    obtain ⟨ha,hsize⟩ := mem_powersetCard.mp hs
    exact hne (pattern_pin hk hz hw (hn n h) (hn n' h') (hv n h)
      (by omega : 2 < S.card) ha (mem_powersetCard.mp hs').1)
  rw [sum_biUnion hd, sum_mul]
  apply sum_congr rfl
  intro n hn'
  have hh : (G n).card = Nat.choose (T n) 3 := by
    simp only [G,T,card_powersetCard,flag_card]
  calc
    _ = ∑ _S ∈ G n, w n * (Nat.choose (T n - 3) (r-3) : ℚ) := by
      apply sum_congr rfl
      intro S hs
      rw [owner_at hd hn' hs]
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, hh]
      have he : (Nat.choose (T n) r : ℚ) * Nat.choose r 3 =
          (Nat.choose (T n) 3 : ℚ) * Nat.choose (T n - 3) (r-3) := by
        exact_mod_cast Nat.choose_mul (n := T n) hr
      rw [mul_assoc (w n),he]
      ring

theorem correlated {k z y r : ℕ} (hk : 18 ≤ k)
    (X : Finset ℕ) (F : ℕ → Finset ℕ)
    (hblock : ∀ n ∈ X, 2^k ≤ n ∧ n < 2^(k+1)) (hy : 2^(k+1) ≤ y^2)
    (hf : ∀ n ∈ X, F n ⊆ induced (k^3) (allowed n (k^3) z))
    (hmat : ∀ n ∈ X, IsMatching (k^3) (F n))
    (hs : (∑ n ∈ X, risk r (toll n z y (support (k^3) (F n)))
        ((F n).card+1-k/3)) < 1) :
    ∀ n ∈ X, k/3 ≤ (wins n (k^3)).card := by
  intro n hn
  obtain ⟨ha,hb⟩ := hblock n hn
  have hsize : 262144 ≤ n := (Nat.pow_le_pow_right (by decide : 0 < 2) hk).trans ha
  have hlog := Nat.log_eq_of_pow_le_of_lt_pow ha hb
  have hh := one_layer hsize (by rw [hlog]) (hb.le.trans hy) (hf n hn) (hmat n hn)
  have ht := risk_control (T := fun i => toll i z y (support (k^3) (F i)))
    (B := fun i => (F i).card+1-k/3) hs n hn
  omega

#print axioms weighted_triples
#print axioms correlated
end Josephus

open Finset
namespace Josephus

/-- Sort the losses. If the third member has zero-based rank i, the two
    smaller members have i.choose 2 choices. u bounds the total number of
    losses, and d counts members still to be chosen after the triple. -/
def prefixCost (u t d : ℕ) :=
  ∑ i ∈ range t, Nat.choose i 2 * Nat.choose (u-(i+1)) d

theorem triple_sum (t : ℕ) : (∑ i ∈ range t, Nat.choose i 2) = Nat.choose t 3 := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [sum_range_succ,ih,Nat.choose_succ_succ t 2,add_comm]

theorem prefix_exact (t d : ℕ) : prefixCost t t d = Nat.choose t (3+d) := by
  induction t generalizing d with
  | zero =>
    rw [prefixCost,sum_range_zero,Nat.choose_eq_zero_of_lt (by omega)]
  | succ t ih =>
    cases d with
    | zero => simp [prefixCost,triple_sum]
    | succ d =>
      have eq : prefixCost (t+1) (t+1) (d+1) = prefixCost t t d + prefixCost t t (d+1) := by
        unfold prefixCost
        rw [sum_range_succ,Nat.sub_self,Nat.choose_eq_zero_of_lt (by omega : 0 < d+1),
          mul_zero,add_zero,← sum_add_distrib]
        apply sum_congr rfl
        intro i hi
        have := mem_range.mp hi
        rw [show t+1-(i+1) = (t-(i+1))+1 by omega,Nat.choose_succ_succ',mul_add]
      rw [eq,ih,ih,← add_assoc 3 d 1,Nat.choose_succ_succ' t (3+d)]

theorem prefix_floor {t b u : ℕ} (ht : t ≤ b) (d : ℕ) :
    Nat.choose t 3 * prefixCost u b d ≤ Nat.choose b 3 * prefixCost u t d := by
  induction b,ht using Nat.le_induction with
  | base => exact le_rfl
  | succ b hb ih =>
    have ha : Nat.choose t 3 * Nat.choose (u-(b+1)) d ≤ prefixCost u t d := by
      rw [← triple_sum,sum_mul]
      apply sum_le_sum
      intro i hi
      have := mem_range.mp hi
      exact Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (by omega))
    have hc := Nat.mul_le_mul_left (Nat.choose b 2) ha
    rw [show prefixCost u (b+1) d = prefixCost u b d +
          Nat.choose b 2 * Nat.choose (u-(b+1)) d by simp only [prefixCost,sum_range_succ],
        Nat.choose_succ_succ' b 2, mul_add, add_mul]
    rw [mul_left_comm (Nat.choose t 3) (Nat.choose b 2)]
    exact (Nat.add_le_add ih hc).trans_eq (add_comm _ _)

/-- On any unresolved input, even the sharpest uniform cap u >= b
    cannot improve the normalized third moment. This includes the increasing
    prefix convention, not only the symmetrized triple count. -/
theorem prefix_obstruction {b u : ℕ} (hbu : b ≤ u) (t d : ℕ) :
    Nat.choose (min t b) 3 * Nat.choose b (3+d) ≤
      Nat.choose b 3 * prefixCost u t d := by
  have hlow : prefixCost b b d ≤ prefixCost u b d := by
    apply sum_le_sum
    intro i _
    exact Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (Nat.sub_le_sub_right hbu _))
  have hhigh : prefixCost u (min t b) d ≤ prefixCost u t d := by
    exact sum_le_sum_of_subset (range_mono (min_le_left _ _))
  rw [← prefix_exact]
  exact (Nat.mul_le_mul_left _ hlow).trans
    ((prefix_floor (u := u) (min_le_right t b) d).trans (Nat.mul_le_mul_left _ hhigh))

#print axioms prefix_exact
#print axioms prefix_obstruction
end Josephus

open Finset
namespace Josephus

/-- An incidence bound that only needs the count of surviving active vertices.
No information about which edges a matching selects is required. -/
theorem support_bound {m : ℕ} {E : Finset ℕ} (he : E ⊆ Icc 1 m) (A : Finset ℕ) :
    (support m E).card ≤ E.card + (induced m A).card + (support m E \ A).card := by
  let L := E.filter fun c => pos c 0 m ∈ A
  let R := E.filter fun c => pos c 1 m ∈ A
  have hs : support m E ∩ A ⊆ (L.image fun c => pos c 0 m) ∪
      (R.image fun c => pos c 1 m) := by
    intro v hv
    obtain ⟨hs,ha⟩ := mem_inter.mp hv
    rcases mem_union.mp hs with hl | hr
    · obtain ⟨c,hc,rfl⟩ := mem_image.mp hl
      exact mem_union_left _ (mem_image.mpr ⟨c,mem_filter.mpr ⟨hc,ha⟩,rfl⟩)
    · obtain ⟨c,hc,rfl⟩ := mem_image.mp hr
      exact mem_union_right _ (mem_image.mpr ⟨c,mem_filter.mpr ⟨hc,ha⟩,rfl⟩)
  have hl : (support m E ∩ A).card ≤ L.card + R.card :=
    (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
  have hu : L ∪ R ⊆ E := union_subset (filter_subset _ _) (filter_subset _ _)
  have hi : L ∩ R ⊆ induced m A := by
    intro c hc
    obtain ⟨ha,hb⟩ := mem_inter.mp hc
    exact mem_filter.mpr ⟨he (mem_filter.mp ha).1,(mem_filter.mp ha).2,(mem_filter.mp hb).2⟩
  have hj := Nat.add_le_add (card_le_card hu) (card_le_card hi)
  rw [card_union_add_card_inter] at hj
  have := card_inter_add_card_sdiff (support m E) A
  omega

theorem coarse_credit {n m z y : ℕ} {E : Finset ℕ} (hn : 262144 ≤ n)
    (hm : m = (Nat.log 2 n)^3) (hy : n ≤ y^2) (he : E ⊆ induced m (allowed n m z)) :
    (support m E).card - E.card ≤ (wins n m).card + toll n z y (support m E) := by
  have ha := support_bound (he.trans (filter_subset _ _)) (chosen n m)
  have hb := vertex_toll hn hm hy (support_in he)
  rw [wins_induced n (by rw [hm]; exact cubic hn)]
  omega

theorem split_toll {z w y : ℕ} (n : ℕ) (V : Finset ℕ) (hw : z ≤ w) (hy : w ≤ y) :
    toll n z y V = toll n z w V + toll n w y V := by
  have he : medium z y = medium z w ∪ medium w y := by
    ext p
    simp only [medium, mem_union, mem_filter, mem_Ioc]
    by_cases hp : p ≤ w <;> grind
  have hd : Disjoint (medium z w) (medium w y) := by
    apply Finset.disjoint_left.mpr
    intro p h h'
    exact (mem_Ioc.mp (mem_filter.mp h').1).1.not_ge (mem_Ioc.mp (mem_filter.mp h).1).2
  unfold toll
  rw [he, sum_union hd]

/-- Separate modular sums with budgets tied to the graph for the same n.
No minimum over the whole class and no selection of matching edges. -/
theorem two_band {k z w y r s : ℕ} (hk : 18 ≤ k) (X : Finset ℕ) (E : ℕ → Finset ℕ)
    (hblock : ∀ n ∈ X, 2^k ≤ n ∧ n < 2^(k+1)) (hy : 2^(k+1) ≤ y^2)
    (he : ∀ n ∈ X, E n ⊆ induced (k^3) (allowed n (k^3) z))
    (hz : z ≤ w) (hw : w ≤ y) :
    let V := fun n => support (k^3) (E n)
    let B := fun n => ((V n).card - (E n).card + 2 - k/3)/2
    (∑ n ∈ X, risk r (toll n z w (V n)) (B n)) < 1 →
    (∑ n ∈ X, risk s (toll n w y (V n)) (B n)) < 1 →
    ∀ n ∈ X, k/3 ≤ (wins n (k^3)).card := by
  intro V B hl hr n hn
  obtain ⟨ha,hb⟩ := hblock n hn
  have hsize : 262144 ≤ n := (Nat.pow_le_pow_right (by decide : 0 < 2) hk).trans ha
  have hlog := Nat.log_eq_of_pow_le_of_lt_pow ha hb
  have hh := coarse_credit hsize (by rw [hlog]) (hb.le.trans hy) (he n hn)
  rw [split_toll n _ hz hw] at hh
  have hl' := risk_control (T := fun i => toll i z w (V i)) (B := B) hl n hn
  have hr' := risk_control (T := fun i => toll i w y (V i)) (B := B) hr n hn
  unfold B V at hl' hr'
  omega

#print axioms support_bound
#print axioms two_band
end Josephus

open Finset
namespace Josephus

theorem choose_scale {t b c r : ℕ} (h : ∀ j < r, b-j ≤ c*(t-j)) :
    Nat.choose b r ≤ c^r * Nat.choose t r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hg := Nat.mul_le_mul (ih (fun j hj => h j (by omega))) (h r (by omega))
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < r+1)
    rw [Nat.choose_succ_right_eq, mul_assoc, Nat.choose_succ_right_eq, pow_succ]
    exact hg.trans_eq (by ring)

theorem moderate_loss {t b r : ℕ} (hb : r ≤ b) (ht : 2*r ≤ t) (hs : b ≤ 2*t) :
    1 ≤ (3:ℚ)^r * risk r t b := by
  have hc : Nat.choose b r ≤ 3^r * Nat.choose t r :=
    choose_scale (fun j hj => by omega)
  have hp := Nat.choose_pos hb
  rw [risk,min_eq_left hb,← mul_div_assoc,one_le_div (by exact_mod_cast hp)]
  exact_mod_cast hc

/-- Any group with at least half the local threshold and at least twice the
    moment order in losses must be small under the sufficient criterion. -/
theorem scale_barrier {X Y : Finset ℕ} {T B : ℕ → ℕ} {r : ℕ}
    (hy : Y ⊆ X)
    (hm : ∀ n ∈ Y, r ≤ B n ∧ 2*r ≤ T n ∧ B n ≤ 2*T n)
    (hs : (∑ n ∈ X, risk r (T n) (B n)) < 1) : Y.card < 3^r := by
  have hc : (Y.card : ℚ) < 3^r := by
    calc
      _ = ∑ _n ∈ Y, (1:ℚ) := by simp
      _ ≤ ∑ n ∈ Y, (3:ℚ)^r * risk r (T n) (B n) := by
          apply sum_le_sum
          intro i hi
          obtain ⟨ha,hb,hc⟩ := hm i hi
          exact moderate_loss ha hb hc
      _ = (3:ℚ)^r * ∑ n ∈ Y, risk r (T n) (B n) := by rw [mul_sum]
      _ ≤ (3:ℚ)^r * ∑ n ∈ X, risk r (T n) (B n) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact sum_le_sum_of_subset_of_nonneg hy (fun _ _ _ => risk_nonneg _ _ _)
      _ < (3:ℚ)^r * 1 := mul_lt_mul_of_pos_left hs (by positivity)
      _ = _ := mul_one _
  exact_mod_cast hc

theorem order_floor {X Y : Finset ℕ} {T B : ℕ → ℕ} {r d : ℕ}
    (hy : Y ⊆ X) (hd : 2^d ≤ Y.card)
    (hm : ∀ n ∈ Y, r ≤ B n ∧ 2*r ≤ T n ∧ B n ≤ 2*T n)
    (hs : (∑ n ∈ X, risk r (T n) (B n)) < 1) : 5*d < 8*r := by
  have h1 := hd.trans_lt (scale_barrier hy hm hs)
  have h2 := Nat.pow_lt_pow_left h1 (by decide : 5 ≠ 0)
  have h3 := Nat.pow_le_pow_left (by decide : 3^5 ≤ 2^8) r
  rw [← pow_mul, mul_comm d, ← pow_mul, mul_comm r] at h2
  rw [← pow_mul, ← pow_mul] at h3
  exact (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp (h2.trans_le h3)

#print axioms order_floor
end Josephus

open Finset
namespace Josephus

/-- Vertex union of the edge blocks being credited. In particular, T may be
    just the tree components. No simplicity or connectedness is required. -/
def verts (m : ℕ) (T : Finset ℕ) (E : ℕ → Finset ℕ) :=
  T.biUnion (fun i => support m (E i))

noncomputable def damaged (n m : ℕ) (V : Finset ℕ) (comp : ℕ → ℕ) :=
  (V \ chosen n m).image comp

theorem clean_edges {m : ℕ} (n : ℕ) (hm : 2 ≤ m) (T : Finset ℕ)
    (E : ℕ → Finset ℕ) (comp : ℕ → ℕ)
    (he : ∀ i ∈ T, E i ⊆ Icc 1 m)
    (hc : ∀ i ∈ T, ∀ v ∈ support m (E i), comp v = i)
    (hd : (↑T : Set ℕ).PairwiseDisjoint E) :
    ∑ i ∈ T \ damaged n m (verts m T E) comp, (E i).card ≤ (wins n m).card := by
  rw [wins_induced n hm]
  let D := damaged n m (verts m T E) comp
  have hdis : (↑(T \ D) : Set ℕ).PairwiseDisjoint E :=
    fun _ hi _ hj hne => hd (mem_sdiff.mp hi).1 (mem_sdiff.mp hj).1 hne
  rw [← card_biUnion hdis]
  apply card_le_card
  intro c h
  obtain ⟨i,hi,hce⟩ := mem_biUnion.mp h
  obtain ⟨hit,hgood⟩ := mem_sdiff.mp hi
  have hall (v : ℕ) (hv : v ∈ support m (E i)) : v ∈ chosen n m := by
    by_contra hbad
    have hV : v ∈ verts m T E := mem_biUnion.mpr ⟨i,hit,hv⟩
    exact hgood (mem_image.mpr ⟨v,mem_sdiff.mpr ⟨hV,hbad⟩,hc i hit v hv⟩)
  exact mem_filter.mpr ⟨he i hit hce,
    hall _ (mem_union_left _ (mem_image.mpr ⟨c,hce,rfl⟩)),
    hall _ (mem_union_right _ (mem_image.mpr ⟨c,hce,rfl⟩))⟩

theorem component_count {m : ℕ} (n : ℕ) (hm : 2 ≤ m) (T : Finset ℕ)
    (E : ℕ → Finset ℕ) (comp : ℕ → ℕ)
    (he : ∀ i ∈ T, E i ⊆ Icc 1 m)
    (hc : ∀ i ∈ T, ∀ v ∈ support m (E i), comp v = i)
    (hd : (↑T : Set ℕ).PairwiseDisjoint E) (hne : ∀ i ∈ T, (E i).Nonempty) :
    T.card ≤ (wins n m).card + (damaged n m (verts m T E) comp).card := by
  let D := damaged n m (verts m T E) comp
  have hh : (T \ D).card ≤ (wins n m).card := by
    calc
      _ = ∑ _i ∈ T \ D, 1 := by simp
      _ ≤ ∑ i ∈ T \ D, (E i).card :=
        sum_le_sum fun i hi => card_pos.mpr (hne i (mem_sdiff.mp hi).1)
      _ ≤ _ := clean_edges n hm T E comp he hc hd
  exact card_le_card_sdiff_add_card.trans (Nat.add_le_add_right hh _)
  
theorem odd_label (v : ℕ) : 3 ≤ label v ∧ label v % 2 = 1 := by
  have h : v+1+2 ≤ label v := Nat.add_two_le_nth_prime _
  have hp : (label v).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  exact ⟨by omega,hp.eq_two_or_odd.resolve_left (by omega)⟩

/-- All labels hit by the same odd prime lie in one progression modulo 2p. -/
theorem per_prime {n p A : ℕ} {V : Finset ℕ} (comp : ℕ → ℕ)
    (hp : p.Prime) (hodd : 2 < p) (ha : ∀ v ∈ V, label v ≤ A) :
    ((struck n V p).image comp).card ≤ (A-3)/(2*p)+1 := by
  let f := fun v => (label v-3)/(2*p)
  have hi : Set.InjOn f (↑(struck n V p) : Set ℕ) := by
    intro a ha' b hb' he
    obtain ⟨_,h1,_⟩ := mem_filter.mp ha'
    obtain ⟨_,h2,_⟩ := mem_filter.mp hb'
    have hc := (Nat.coprime_primes Nat.prime_two hp).mpr hodd.ne
    have heq : label a ≡ label b [MOD 2*p] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
        ⟨(odd_label a).2.trans (odd_label b).2.symm,h1.trans h2.symm⟩
    have h3 := Nat.ModEq.sub_right (odd_label a).1 (odd_label b).1 heq
    have h4 := (Nat.modEq_iff_eq_of_div_eq (show (label a-3)/(2*p) = (label b-3)/(2*p) from he)).mp h3
    exact label_injective (by have := (odd_label a).1; have := (odd_label b).1; omega)
  have hs : (struck n V p).image f ⊆ range ((A-3)/(2*p)+1) := by
    intro i hi'
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi'
    exact mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (Nat.sub_le_sub_right (ha v (mem_filter.mp hv).1) 3)))
  have h := card_le_card hs
  rw [card_image_of_injOn hi,card_range] at h
  exact card_image_le.trans h

theorem one_component_per_prime {k n p : ℕ} {V : Finset ℕ} (comp : ℕ → ℕ)
    (hk : 64 ≤ k) (hp : p.Prime) (hz : preCut k < p) (hv : V ⊆ range (k^3)) :
    ((struck n V p).image comp).card ≤ 1 := by
  have hl := (preCut_range hk).1.trans_lt hz
  have h2 := (limit k (by omega)).1
  have h := per_prime (n := n) comp hp (by omega) (fun v h => label_le (k := k) (by omega) (mem_range.mp (hv h)))
  rwa [Nat.div_eq_of_lt (by omega : (bound k - 3) < 2*p)] at h

#print axioms clean_edges
#print axioms component_count
#print axioms per_prime
#print axioms one_component_per_prime
end Josephus

open Finset
namespace Josephus

/-- Smallest possible half-sum of two odd factors. -/
def center (n A : ℕ) := Nat.sqrt (n-A-1) + 1

theorem center_range {n A : ℕ} (hn : A < n) :
    (center n A - 1)^2 < n-A ∧ n ≤ (center n A)^2 + A := by
  have h := Nat.sqrt_le' (n-A-1)
  have hl := Nat.sqrt_lt'.mp (Nat.lt_succ_self (Nat.sqrt (n-A-1)))
  rw [Nat.succ_eq_add_one] at hl
  unfold center
  rw [Nat.add_sub_cancel]
  omega

/-- A near-square factorization is confined to one half-sum, across *all*
    primes in the indicated band. -/
theorem sum_pinned {n A D x p q : ℕ} (hn : A < n)
    (hd : A + (D+1)^2 ≤ 2*center n A) (hx : x ≤ A)
    (he : n = x + p*q) (hp : Odd p) (hq : Odd q) (horder : p ≤ q)
    (hnear : center n A ≤ p+D) :
    ∃ d : ℕ, p + d = center n A ∧ d ≤ D ∧ n + d^2 = (center n A)^2 + x := by
  let s := center n A
  have hs : 0 < s := Nat.succ_pos _
  obtain ⟨ha,hb⟩ := center_range hn
  change (s-1)^2 < n-A at ha
  change n ≤ s^2 + A at hb
  change A + (D+1)^2 ≤ 2*s at hd
  change s ≤ p+D at hnear
  have hd' : D < s := by nlinarith
  obtain ⟨u,hu⟩ := hp
  obtain ⟨v,hv⟩ := hq
  let d := v-u
  have hq' : q = p + 2*d := by unfold d; omega
  have hid : n + d^2 = (p+d)^2 + x := by rw [he,hq']; ring
  have hm : s ≤ p+d := by
    by_contra! hlt
    have hu' := Nat.pow_le_pow_left (show p+d ≤ s-1 by omega) 2
    omega
  have hmax : p+d ≤ s := by
    by_contra! hgt
    obtain ⟨b,hb'⟩ := Nat.exists_eq_add_of_le (show s+1 ≤ p+d by omega)
    have hd'' : d ≤ D+1+b := by omega
    have hu' := Nat.pow_le_pow_left hd'' 2
    have hpos := Nat.mul_le_mul_right b hd'.le
    rw [hb'] at hid
    nlinarith
  have heq := le_antisymm hmax hm
  rw [heq] at hid
  exact ⟨d,heq,by omega,hid⟩

def distanceCode (n A x : ℕ) := Nat.sqrt ((center n A)^2 + x - n)

noncomputable def nearBand (n A D : ℕ) (V : Finset ℕ) : Finset ℕ := by
  classical
  exact V.filter fun v => ∃ p q : ℕ, Odd p ∧ Odd q ∧ p ≤ q ∧
    center n A ≤ p+D ∧ n = label v + p*q

theorem near_info {n A D v : ℕ} {V : Finset ℕ}
    (hn : A < n) (hd : A + (D+1)^2 ≤ 2*center n A)
    (ha : ∀ v ∈ V, label v ≤ A) (hv : v ∈ nearBand n A D V) :
    let d := distanceCode n A (label v)
    label v ≤ A ∧ n + d^2 = (center n A)^2 + label v ∧
    ∃ u : ℕ, 2*u+1+d = center n A := by
  classical
  unfold nearBand at hv
  obtain ⟨h, p,q,hp,hq,horder,hnear,he⟩ := mem_filter.mp hv
  obtain ⟨d,hp',_,he'⟩ := sum_pinned hn hd (ha v h) he hp hq horder hnear
  have ht : distanceCode n A (label v) = d := by
    rw [distanceCode,← he',Nat.add_sub_cancel_left,Nat.sqrt_eq'] 
  obtain ⟨u,hu⟩ := hp
  dsimp only
  rw [ht]
  exact ⟨ha v h,he',u,by omega⟩

theorem near_spacing {n A D v w : ℕ} {V : Finset ℕ}
    (hn : A < n) (hd : A + (D+1)^2 ≤ 2*center n A)
    (ha : ∀ v ∈ V, label v ≤ A) (hv : v ∈ nearBand n A D V)
    (hw : w ∈ nearBand n A D V)
    (hl : distanceCode n A (label v) ≤ distanceCode n A (label w)) :
    let a := distanceCode n A (label v)
    let b := distanceCode n A (label w)
    (b-a)^2 ≤ A-3 ∧ (v ≠ w → 4*b ≤ A+1) ∧ (a/2 = b/2 → v = w) := by
  obtain ⟨hx,he,u,hu⟩ := near_info hn hd ha hv
  obtain ⟨hy,hf,t,ht⟩ := near_info hn hd ha hw
  intro a b
  have h3 := (odd_label v).1
  have heq : a = b → v = w := by
    intro h
    change n + a^2 = _ at he
    change n + b^2 = _ at hf
    rw [h] at he
    exact label_injective (by omega)
  change a ≤ b at hl
  change 2*u+1+a = _ at hu
  change 2*t+1+b = _ at ht
  change n + a^2 = _ at he
  change n + b^2 = _ at hf
  have hdiff : b^2+3 ≤ a^2+A := by omega
  refine ⟨?_,?_,fun h => heq (by omega)⟩
  · have h0 := Nat.sub_add_cancel hl
    have h1 : (b-a)^2+3 ≤ A := by
      have ht' := congrArg (fun i : ℕ => i^2) h0
      nlinarith
    omega
  · intro hne
    have h2 : a+2 ≤ b := by omega
    have hsq := Nat.pow_le_pow_left (by omega : a ≤ b-2) 2
    have h0 : b-2+2 = b := by omega
    have ht' := congrArg (fun i : ℕ => i^2) h0
    nlinarith

theorem near_cap {n A D : ℕ} {V : Finset ℕ} (comp : ℕ → ℕ)
    (hn : A < n) (hd : A + (D+1)^2 ≤ 2*center n A)
    (ha : ∀ v ∈ V, label v ≤ A) :
    ((nearBand n A D V).image comp).card ≤ Nat.sqrt (A-3)/2+1 := by
  let d := fun v => distanceCode n A (label v)
  let S := nearBand n A D V
  apply card_image_le.trans
  by_cases h : S.Nonempty
  · obtain ⟨a,hm,hmin⟩ := S.exists_min_image d h
    let f := fun v => (d v - d a)/2
    have hb (v : ℕ) (hv : v ∈ S) : (d v - d a)^2 ≤ A-3 :=
      (near_spacing hn hd ha hm hv (hmin v hv)).1
    have hs : S.image f ⊆ range (Nat.sqrt (A-3)/2+1) := by
      intro i hi
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_sqrt'.mpr (hb v hv))))
    have hi : Set.InjOn f (↑S : Set ℕ) := by
      intro v hv w hw he
      have h1 := hmin v hv
      have h2 := hmin w hw
      change (d v - d a)/2 = (d w - d a)/2 at he
      obtain ⟨_,_,u,hu⟩ := near_info hn hd ha hv
      obtain ⟨_,_,t,ht⟩ := near_info hn hd ha hw
      change 2*u+1+d v = _ at hu
      change 2*t+1+d w = _ at ht
      have heq : d v = d w := by omega
      exact (near_spacing hn hd ha hv hw heq.le).2.2 (congrArg (fun x : ℕ => x/2) heq)
    have hh := card_le_card hs
    rw [card_image_of_injOn hi,card_range] at hh
    exact hh
  · have he : S = ∅ := not_nonempty_iff_eq_empty.mp h
    change S.card ≤ _
    simp [he]

theorem near_one {n A D : ℕ} {V : Finset ℕ} (comp : ℕ → ℕ)
    (hn : A < n) (hd : A + (D+1)^2 ≤ 2*center n A)
    (ha : ∀ v ∈ V, label v ≤ A)
    (hfar : 16*n + (A+1)^2 < 16*(center n A)^2) :
    ((nearBand n A D V).image comp).card ≤ 1 := by
  apply card_image_le.trans
  rw [card_le_one]
  have aux (v : ℕ) (hv : v ∈ nearBand n A D V) (w : ℕ) (hw : w ∈ nearBand n A D V)
      (hl : distanceCode n A (label v) ≤ distanceCode n A (label w)) : v = w := by
    by_contra hne
    have hu := (near_spacing hn hd ha hv hw hl).2.1 hne
    have hs := Nat.pow_le_pow_left hu 2
    have he := (near_info hn hd ha hw).2.1
    nlinarith
  intro v hv w hw
  rcases le_total (distanceCode n A (label v)) (distanceCode n A (label w)) with hl | hl
  · exact aux v hv w hw hl
  · exact (aux w hw v hv hl).symm

#print axioms near_cap
#print axioms near_one
#print axioms sum_pinned
#print axioms near_spacing
end Josephus

open Finset
namespace Josephus

def width (k : ℕ) := 2^(k/4-1) - 1

def nearCost (n A : ℕ) :=
  if 16*n + (A+1)^2 < 16*(center n A)^2 then 1 else Nat.sqrt (A-3)/2+1

theorem width_valid {n k : ℕ} (hk : 64 ≤ k) (hn : 2^k ≤ n) :
    bound k < n ∧ bound k + (width k + 1)^2 ≤ 2*center n (bound k) := by
  let R := (2:ℕ)^(k/2)
  have hR : 4 ≤ R := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ k/2)
  have hR' : R^2 ≤ n := by
    unfold R
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)).trans hn
  have ha : bound k * 2 ≤ R := by
    apply (Nat.mul_le_mul_right 2 (preCut_range hk).1).trans
    unfold preCut R
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hb : (width k+1)^2 * 2 ≤ R := by
    unfold width R
    rw [Nat.sub_add_cancel (Nat.one_le_pow (k/4-1) _ (by decide : 0 < 2)),← pow_mul,← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hl : bound k < n := by nlinarith
  refine ⟨hl,?_⟩
  have hh := (center_range hl).2
  have hrc : R ≤ 2*center n (bound k) := by
    by_contra! hlt
    have hs := Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)
    nlinarith
  omega

theorem band_uniform {k n : ℕ} {V : Finset ℕ} (comp : ℕ → ℕ)
    (hk : 64 ≤ k) (hn : 2^k ≤ n) (hv : V ⊆ range (k^3)) :
    ((nearBand n (bound k) (width k) V).image comp).card ≤ nearCost n (bound k) := by
  obtain ⟨ha,hb⟩ := width_valid hk hn
  have hl : ∀ v ∈ V, label v ≤ bound k := fun v h =>
    label_le (by omega) (mem_range.mp (hv h))
  unfold nearCost
  split
  · exact near_one comp ha hb hl (by assumption)
  · exact near_cap comp ha hb hl

def exceptional (k : ℕ) := (Ico (2^k) (2^(k+1))).filter
  fun n => 16*(center n (bound k))^2 ≤ 16*n + (bound k+1)^2

/-- Counts all inputs, even and odd. A fixed square gives only a short interval. -/
theorem exception_count (k : ℕ) (hk : 64 ≤ k) :
    (exceptional k).card ≤ cutoff k * (bound k + (bound k+1)^2/16 + 1) := by
  let A := bound k
  let Y := cutoff k
  let L := A + (A+1)^2/16
  let f := fun n => (center n A - 1, (center n A)^2 + A - n)
  have hband (n : ℕ) (h : n ∈ exceptional k) :
      0 < center n A ∧ center n A ≤ Y ∧ n ≤ (center n A)^2 + A ∧
        (center n A)^2 + A - n ≤ L := by
    obtain ⟨hi,hfar⟩ := mem_filter.mp h
    obtain ⟨ha,hb⟩ := mem_Ico.mp hi
    have hn : A < n := (width_valid hk ha).1
    obtain ⟨h1,h2⟩ := center_range hn
    have hy : n < Y^2 := (range_cutoff (by omega) ha hb).2
    have h3 : center n A ≤ Y := by
      by_contra! hlt
      have hs := Nat.pow_le_pow_left (show Y ≤ center n A - 1 by omega) 2
      omega
    have h4 : 0 < center n A := Nat.succ_pos _
    change 16*(center n A)^2 ≤ 16*n + (A+1)^2 at hfar
    unfold L
    exact ⟨h4,h3,h2,by omega⟩
  have hf : (exceptional k).image f ⊆ (range Y) ×ˢ (range (L+1)) := by
    intro w hw
    obtain ⟨n,h,rfl⟩ := mem_image.mp hw
    obtain ⟨h1,h2,h3,h4⟩ := hband n h
    exact mem_product.mpr ⟨mem_range.mpr (by omega : center n A-1 < Y),
      mem_range.mpr (by omega : (center n A)^2+A-n < L+1)⟩
  have hi : Set.InjOn f (↑(exceptional k) : Set ℕ) := by
    intro n h m h' he
    obtain ⟨hn,_,hn',_⟩ := hband n h
    obtain ⟨hm,_,hm',_⟩ := hband m h'
    have he1 : center n A - 1 = center m A - 1 := congrArg Prod.fst he
    have he2 : (center n A)^2 + A - n = (center m A)^2 + A - m := congrArg Prod.snd he
    have hd : center n A = center m A := by omega
    rw [hd] at hn' he2
    omega
  have hh := card_le_card hf
  rw [card_image_of_injOn hi,card_product,card_range,card_range] at hh
  exact hh

#print axioms band_uniform
#print axioms exception_count
end Josephus

open Finset
namespace Josephus

/-- Depends on n and k only, not on any component, matching or degree.
    For these p the label is the remainder and the cofactor is the quotient. -/
def outerFactors (n k : ℕ) :=
  (medium (preCut k) (center n (bound k) - (width k + 1))).filter fun p =>
    3 ≤ n%p ∧ n%p ≤ bound k ∧ (n%p).Prime ∧ (n/p).Prime ∧ p ≤ n/p

theorem block_cover {n k : ℕ} (hk : 64 ≤ k) (hl : 2^k ≤ n) (hu : n < 2^(k+1))
    (V : Finset ℕ) (comp : ℕ → ℕ) (hv : V ⊆ allowed n (k^3) (preCut k)) :
    (damaged n (k^3) V comp).card ≤ nearCost n (bound k) + (outerFactors n k).card := by
  let A := bound k
  let D := width k
  let s := center n A
  let z := preCut k
  let R := nearBand n A D V
  let G := fun p => (struck n V p).image comp
  have hV : V ⊆ range (k^3) := hv.trans (filter_subset _ _)
  obtain ⟨hz,hw,_⟩ := preCut_range hk
  have ht := hu.trans_le hw
  have h2 := (limit k (by omega)).1
  have h4 := (limit k (by omega)).2.1
  have hsize := (growth k (by omega)).trans hl
  have hs : damaged n (k^3) V comp ⊆ R.image comp ∪ (outerFactors n k).biUnion G := by
    intro i hi
    obtain ⟨v,hv',rfl⟩ := mem_image.mp hi
    obtain ⟨hvV,hbad⟩ := mem_sdiff.mp hv'
    obtain ⟨hvr,hallowed⟩ := mem_filter.mp (hv hvV)
    have hb := label_le (k := k) (by omega) (mem_range.mp hvr)
    have hx : 2 ≤ n-label v := by omega
    have hf := (residue_iff (by omega : label v < n) hx).mpr hallowed
    have hc : ¬(n-label v).Prime := fun hp => hbad (mem_filter.mpr ⟨hvr,hp⟩)
    obtain ⟨p,q,hp,hq,hzp,hord,he⟩ :=
      (two_factors hx (by omega : n-label v < (preCut k)^3) hf).mp hc
    have he' : n = label v + p*q := by omega
    have hsmall : label v < p := (hb.trans hz).trans_lt hzp
    have hrem : n%p = label v := by
      rw [he',Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hsmall]
    have hdiv : n/p = q := by
      rw [he',Nat.add_mul_div_left _ _ hp.pos,Nat.div_eq_of_lt hsmall,zero_add]
    by_cases hnear : s ≤ p+D
    · apply mem_union_left
      refine mem_image.mpr ⟨v,?_,rfl⟩
      classical
      unfold R nearBand
      exact mem_filter.mpr ⟨hvV,p,q,hp.odd_of_ne_two (by omega),hq.odd_of_ne_two (by omega),
        hord,hnear,he'⟩
    · apply mem_union_right
      have hp' : p ∈ outerFactors n k := by
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hzp,?_⟩,hp⟩,?_⟩
        · change p ≤ s-(D+1)
          omega
        · rw [hrem,hdiv]
          exact ⟨(odd_label v).1,hb,Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _,hq,hord⟩
      refine mem_biUnion.mpr ⟨p,hp',mem_image.mpr ⟨v,mem_filter.mpr ⟨hvV,?_,?_⟩,rfl⟩⟩
      · rw [Nat.mod_eq_of_lt hsmall,hrem]
      · rw [he,sq]
        exact Nat.mul_le_mul_left p hord
  have houter : ((outerFactors n k).biUnion G).card ≤ (outerFactors n k).card := by
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _p ∈ outerFactors n k, 1 := by
        apply sum_le_sum
        intro p hp
        obtain ⟨hpr,hprime⟩ := mem_filter.mp (mem_filter.mp hp).1
        exact one_component_per_prime comp hk hprime (mem_Ioc.mp hpr).1 hV
      _ = _ := by simp
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add (band_uniform comp hk hl hV) houter))

theorem tree_sieve {n k : ℕ} (hk : 64 ≤ k) (hl : 2^k ≤ n) (hu : n < 2^(k+1))
    (T : Finset ℕ) (E : ℕ → Finset ℕ) (comp : ℕ → ℕ)
    (he : ∀ i ∈ T, E i ⊆ induced (k^3) (allowed n (k^3) (preCut k)))
    (hc : ∀ i ∈ T, ∀ v ∈ support (k^3) (E i), comp v = i)
    (hd : (↑T : Set ℕ).PairwiseDisjoint E) (hne : ∀ i ∈ T, (E i).Nonempty) :
    T.card ≤ (wins n (k^3)).card + (nearCost n (bound k) + (outerFactors n k).card) := by
  have hm := (show 2 ≤ 64^3 by decide).trans (Nat.pow_le_pow_left hk 3)
  have hv : verts (k^3) T E ⊆ allowed n (k^3) (preCut k) := by
    intro v h
    obtain ⟨i,hi,hh⟩ := mem_biUnion.mp h
    exact support_in (he i hi) hh
  exact (component_count n hm T E comp (fun i hi => (he i hi).trans (filter_subset _ _))
    hc hd hne).trans (Nat.add_le_add_left (block_cover hk hl hu _ comp hv) _)

#print axioms block_cover
#print axioms tree_sieve
end Josephus

open Finset
namespace Josephus

theorem power_budget (k : ℕ) (hk : 128 ≤ k) :
    (2:ℕ)^8 * k^8 ≤ 2^((k+1)/2) := by
  have hh : (2:ℕ)^16 * k^16 ≤ 2^k := by
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have hg : (k+1)^16 ≤ 2*k^16 := by
        obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hk
        rw [hu]
        ring_nf
        omega
      rw [pow_succ 2 k]
      exact (Nat.mul_le_mul_left (2^16) hg).trans
        ((show (2:ℕ)^16 * (2*k^16) = 2^16*k^16*2 by ring).le.trans
          (Nat.mul_le_mul_right 2 ih))
  by_contra! h
  have hs := Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at hs
  have he : 2^k ≤ (2:ℕ)^((k+1)/2*2) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  exact hs.not_ge (hh.trans he)

/-- At most 1/512 of the even inputs can lie in the square exceptions.
    The left-hand side actually includes the odd inputs as well. -/
theorem exception_density {k : ℕ} (hk : 128 ≤ k) :
    1024 * (exceptional k).card ≤ 2^k := by
  have hh := exception_count k (by omega)
  have h1 := (limit k (by omega)).2.1
  have h2 : 16 ≤ k^4 := (by decide : 16 ≤ 128^4).trans (Nat.pow_le_pow_left hk 4)
  have hs := Nat.pow_le_pow_left (show bound k + 1 ≤ k^4 by omega) 2
  have ht : 16*k^4 ≤ (k^4)^2 := by rw [sq (k^4)]; exact Nat.mul_le_mul_right _ h2
  have h8 : (k^4)^2 = k^8 := by ring
  have h3 : 8*(bound k + (bound k+1)^2/16 + 1) ≤ k^8 := by omega
  calc
    _ ≤ 1024*(cutoff k * (bound k + (bound k+1)^2/16 + 1)) := Nat.mul_le_mul_left 1024 hh
    _ = 2^(k/2) * (2^8 * (8*(bound k + (bound k+1)^2/16 + 1))) := by
        rw [cutoff,show (k+2)/2=k/2+1 by omega,pow_succ]
        ring
    _ ≤ 2^(k/2) * 2^((k+1)/2) := Nat.mul_le_mul_left _
        ((Nat.mul_le_mul_left (2^8) h3).trans (power_budget k hk))
    _ = _ := by rw [← pow_add, show k/2+(k+1)/2=k by omega]

/-- Exact correction to the signed vertex-minus-edge lower bound when the
    credited components are trees. Index sets T and C are tree and cyclic
    components respectively, and loss counts vertices in each component. -/
theorem correction (T C : Finset ℕ) (v e loss : ℕ → ℕ)
    (ht : ∀ i ∈ T, v i = e i + 1) (hc : ∀ i ∈ C, v i ≤ e i) :
    (T.filter (fun i => loss i = 0)).card +
      (∑ i ∈ T, e i) + (∑ i ∈ C, e i) + (∑ i ∈ T, loss i) + (∑ i ∈ C, loss i) =
      (∑ i ∈ T, v i) + (∑ i ∈ C, v i) +
      (∑ i ∈ T, (loss i - 1)) + (∑ i ∈ C, loss i) + (∑ i ∈ C, (e i - v i)) := by
  have h1 : ∑ i ∈ T, v i = (∑ i ∈ T, e i) + T.card := by
    exact (sum_congr rfl ht).trans (by simp [sum_add_distrib])
  have h2 : ∑ i ∈ C, e i = (∑ i ∈ C, v i) + ∑ i ∈ C, (e i - v i) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun i hi => by have := hc i hi; omega)
  have h3 : (T.filter (fun i => loss i = 0)).card + (∑ i ∈ T, loss i) =
      T.card + (∑ i ∈ T, (loss i - 1)) := by
    have ho : ∑ _i ∈ T, (1:ℕ) = T.card := by simp
    have ht' : ∑ i ∈ T, (if loss i = 0 then (1:ℕ) else 0) =
        (T.filter (fun i => loss i = 0)).card := by rw [← sum_filter]; simp
    rw [← ht',← ho,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    split <;> omega
  omega
#print axioms exception_density
#print axioms correction
end Josephus

open Finset
namespace Josephus

/-- At large k the outer cutoff is far enough from the center that even
    the extremal allowed seat interval cannot contain a repeated half-sum. -/
theorem outer_width {k : ℕ} (hk : 128 ≤ k) : bound k ≤ width k := by
  have h1 := power_budget k hk
  have h3 : 2^(8+2*(k/4-1)) ≥ (2:ℕ)^((k+1)/2) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hu : k^8 ≤ (2^(k/4-1))^2 := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2^8)
    rw [← pow_mul, ← pow_add, mul_comm (k/4-1) 2]
    exact h1.trans h3
  have hv : k^4 ≤ 2^(k/4-1) := by
    by_contra! h
    have hh := Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)
    rw [← pow_mul k] at hh
    exact hh.not_ge hu
  have hl := (limit k (by omega)).2.1
  unfold width
  omega

theorem outer_data {k n p : ℕ} (hk : 64 ≤ k) (hn : 2^k ≤ n)
    (hp : p ∈ outerFactors n k) :
    p + width k < center n (bound k) ∧ 3 ≤ n%p ∧ n%p ≤ bound k ∧
    p ≤ n/p ∧ center n (bound k) ≤ (p+n/p)/2 ∧ (p+n/p)%2 = 0 := by
  obtain ⟨hm,hx,ha,_,hq,ho⟩ := mem_filter.mp hp
  obtain ⟨hs,hp'⟩ := mem_filter.mp hm
  obtain ⟨hz,hu⟩ := mem_Ioc.mp hs
  have hbp := (preCut_range hk).1.trans_lt hz
  have hna := (width_valid hk hn).1
  have h3 := (limit k (by omega)).1
  have hpr := Nat.mod_add_div n p
  obtain ⟨a,ha'⟩ := hp'.odd_of_ne_two (by omega)
  obtain ⟨b,hb'⟩ := hq.odd_of_ne_two (by omega)
  have h0 := (center_range hna).1
  have hle : p*(n/p) ≤ ((p+n/p)/2)^2 := by
    have he : (p+n/p)/2 = a+b+1 := by omega
    rw [he]
    nlinarith [Nat.add_sub_of_le (show a ≤ b by omega), Nat.zero_le ((b-a)^2),
      congrArg (fun t : ℕ => t^2) (Nat.sub_add_cancel (show a ≤ b by omega)),
      congrArg (fun t : ℕ => a*t) (Nat.sub_add_cancel (show a ≤ b by omega))]
  have hc : center n (bound k) ≤ (p+n/p)/2 := by
    by_contra! hlt
    have ht := Nat.pow_le_pow_left (show (p+n/p)/2 ≤ center n (bound k)-1 by omega) 2
    omega
  exact ⟨by omega,hx,ha,ho,hc,by omega⟩

theorem strict_outer_sum {k n p r : ℕ} (hk : 128 ≤ k) (hn : 2^k ≤ n)
    (hp : p ∈ outerFactors n k) (hr : r ∈ outerFactors n k) (hlt : p < r) :
    (r+n/r)/2 < (p+n/p)/2 := by
  obtain ⟨hp1,hp2,hp3,hp4,hp5,hp6⟩ := outer_data (by omega) hn hp
  obtain ⟨hr1,hr2,hr3,hr4,hr5,hr6⟩ := outer_data (by omega) hn hr
  have hwidth := outer_width hk
  have hpr := Nat.mod_add_div n p
  have hrr := Nat.mod_add_div n r
  by_contra! h
  have hle : p+n/p ≤ r+n/r := by omega
  have hgap : p+bound k < n/r := by omega
  have hgap' := Nat.mul_le_mul_left p hle
  have hprod : bound k < (r-p)*(n/r-p) := by
    exact lt_of_lt_of_le (show bound k < n/r-p by omega)
      (Nat.le_mul_of_pos_left _ (by omega))
  have hmul : (r-p)*(n/r-p) + r*p + p*(n/r) = r*(n/r) + p*p := by
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hlt.le
    obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le (show p ≤ n/r by omega)
    rw [hb,ha,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
    ring
  nlinarith

theorem outer_sum_count {k n : ℕ} (hk : 128 ≤ k) (hn : 2^k ≤ n) :
    ((outerFactors n k).image (fun p => (p+n/p)/2)).card = (outerFactors n k).card := by
  apply card_image_of_injOn
  intro p hp r hr he
  rcases lt_trichotomy p r with h|h|h
  · exact False.elim ((strict_outer_sum hk hn hp hr h).ne he.symm)
  · exact h
  · exact False.elim ((strict_outer_sum hk hn hr hp h).ne he)

#print axioms outer_width
#print axioms strict_outer_sum
#print axioms outer_sum_count
end Josephus

namespace Josephus

/-- Three points (p,q+c+a), (p+b,q+c), (p+b+d,q). Their products
    are n-X, n-Y and n-Z, respectively. No primality assumption. -/
theorem defect_identity {n X Y Z p q a b c d : ℕ}
    (hx : n = X+p*(q+c+a)) (hy : n = Y+(p+b)*(q+c))
    (hz : n = Z+(p+b+d)*q) :
    (p+b)*(a*d) + d*X + b*Z =
      (p+b)*(b*c) + b*d*(a+c) + (b+d)*Y := by
  have h1 := congrArg (fun x : ℕ => d*x) (hx.symm.trans hy)
  have h2 := congrArg (fun x : ℕ => b*x) (hz.symm.trans hy)
  nlinarith

/-- A small enough rectangle forces all three points onto a line, and
    the cross product of the steps of that line is at most the label span. -/
theorem short_box {n X Y Z A p q a b c d : ℕ}
    (hx : n = X+p*(q+c+a)) (hy : n = Y+(p+b)*(q+c))
    (hz : n = Z+(p+b+d)*q) (hb : 0 < b) (hd : 0 < d)
    (hX : 3 ≤ X ∧ X ≤ A) (hY : 3 ≤ Y ∧ Y ≤ A) (hZ : 3 ≤ Z ∧ Z ≤ A)
    (hsmall : b*d*(a+c) + (b+d)*(A-3) < p+b) :
    a*d = b*c ∧ a*d ≤ A-3 := by
  have he := defect_identity hx hy hz
  have ha : (b+d)*A = (b+d)*(A-3)+(b+d)*3 := by
    rw [← mul_add, Nat.sub_add_cancel (by omega)]
  have h1 : d*X+b*Z ≤ (b+d)*A := by
    rw [add_mul,add_comm (b*A)]
    exact Nat.add_le_add (Nat.mul_le_mul_left d hX.2) (Nat.mul_le_mul_left b hZ.2)
  have h2 : (b+d)*3 ≤ d*X+b*Z := by
    rw [add_mul,add_comm (b*3)]
    exact Nat.add_le_add (Nat.mul_le_mul_left d hX.1) (Nat.mul_le_mul_left b hZ.1)
  have h3 := Nat.mul_le_mul_left (b+d) hY.2
  have h4 := Nat.mul_le_mul_left (b+d) hY.1
  have hdet : a*d = b*c := by
    rcases lt_trichotomy (a*d) (b*c) with h|h|h
    · have ht := Nat.mul_le_mul_left (p+b) (show a*d+1 ≤ b*c from h)
      rw [mul_add,mul_one] at ht
      omega
    · exact h
    · have ht := Nat.mul_le_mul_left (p+b) (show b*c+1 ≤ a*d from h)
      rw [mul_add,mul_one] at ht
      omega
  have hrel : b*d*(a+c) = (b+d)*(a*d) := by
    have ht := congrArg (fun x : ℕ => d*x) hdet
    nlinarith
  rw [hrel,hdet] at he
  refine ⟨hdet,?_⟩
  rw [hdet]
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < b+d)
  omega

/-- Testable rectangular criterion involving only the box dimensions and
    the label cap, not the individual products. -/
theorem rectangle_obstruction {n X Y Z A p q a b c d H K : ℕ}
    (hx : n = X+p*(q+c+a)) (hy : n = Y+(p+b)*(q+c))
    (hz : n = Z+(p+b+d)*q) (hb : 0 < b) (hd : 0 < d)
    (hX : 3 ≤ X ∧ X ≤ A) (hY : 3 ≤ Y ∧ Y ≤ A) (hZ : 3 ≤ Z ∧ Z ≤ A)
    (hH : b+d ≤ H) (hK : a+c ≤ K)
    (hsmall : H^2*K + H*(A-3) < p)
    (hsteep : A*p + A < q) : False := by
  have hbd : b*d ≤ H^2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  have hlt := Nat.add_le_add (Nat.mul_le_mul hbd hK) (Nat.mul_le_mul_right (A-3) hH)
  have h := (short_box hx hy hz hb hd hX hY hZ (by omega)).2
  have hl : a ≤ A := by
    have := Nat.le_mul_of_pos_right a hd
    omega
  have hu := Nat.mul_le_mul_right p hl
  have hq := Nat.le_mul_of_pos_left (q+c) hb
  nlinarith

#print axioms defect_identity
#print axioms rectangle_obstruction
end Josephus

open Finset
namespace Josephus

theorem odd_residue {p n v : ℕ} (he : Even n) (hp : p.Prime) (hg : 2 < p) :
    label v ≡ n [MOD p] ↔ label v ≡ n+p [MOD 2*p] := by
  have hc := (Nat.coprime_primes Nat.prime_two hp).mpr hg.ne
  have h2 : label v ≡ n+p [MOD 2] := by
    have ha := hp.eq_two_or_odd.resolve_left hg.ne'
    have hb := Nat.even_iff.mp he
    rw [Nat.ModEq,Nat.add_mod,hb,ha,(odd_label v).2]
  rw [← Nat.modEq_and_modEq_iff_modEq_mul hc,and_iff_right h2]
  simp only [Nat.ModEq,Nat.add_mod_right]

/-- Two labels at distinct odd primes pin the same input in the block as
    soon as the combined modulus *including parity* reaches its width. -/
theorem even_pair_pin {k p q n n' x y : ℕ}
    (hn : 2^k ≤ n ∧ n < 2^(k+1) ∧ Even n)
    (hn' : 2^k ≤ n' ∧ n' < 2^(k+1) ∧ Even n')
    (hp : p.Prime) (hq : q.Prime) (hg : 2 < p) (hg' : 2 < q) (hne : p ≠ q)
    (hw : 2^k ≤ 2*p*q)
    (ha : n % p = x % p ∧ n' % p = x % p)
    (hb : n % q = y % q ∧ n' % q = y % q) : n = n' := by
  have hc := (Nat.coprime_primes Nat.prime_two hp).mpr hg.ne
  have hd : (2*p).Coprime q := Nat.coprime_mul_iff_left.mpr
    ⟨(Nat.coprime_primes Nat.prime_two hq).mpr hg'.ne,(Nat.coprime_primes hp hq).mpr hne⟩
  have he : n ≡ n' [MOD 2] := (Nat.even_iff.mp hn.2.2).trans (Nat.even_iff.mp hn'.2.2).symm
  have h1 : n ≡ n' [MOD 2*p] := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
    ⟨he,ha.1.trans ha.2.symm⟩
  have h2 := (Nat.modEq_and_modEq_iff_modEq_mul hd).mp
    ⟨h1,show n ≡ n' [MOD q] from hb.1.trans hb.2.symm⟩
  rw [pow_succ] at hn hn'
  apply h2.eq_of_abs_lt
  rw [abs_lt]
  constructor <;> omega

noncomputable def reach (n : ℕ) (V : Finset ℕ) (comp : ℕ → ℕ) (p : ℕ) :=
  (struck n V p).image comp

noncomputable def coverage (n : ℕ) (V : Finset ℕ) (comp : ℕ → ℕ) (I : Finset ℕ) :=
  I.biUnion (reach n V comp)

theorem coverage_union (n : ℕ) (V : Finset ℕ) (comp : ℕ → ℕ) (I J : Finset ℕ) :
    coverage n V comp (I ∪ J) = coverage n V comp I ∪ coverage n V comp J := by
  ext i
  simp only [coverage,mem_biUnion,mem_union]
  grind

theorem coverage_exact {n m z y : ℕ} (hn : 262144 ≤ n) (hm : m = (Nat.log 2 n)^3)
    (hy : n ≤ y^2) (V : Finset ℕ) (comp : ℕ → ℕ) (hv : V ⊆ allowed n m z) :
    damaged n m V comp = coverage n V comp (medium z y) := by
  have aux (v : ℕ) (h : v ∈ V) : 2 ≤ n - label v := by
    have hj := (mem_range.mp (mem_filter.mp (hv h)).1).trans_eq hm
    have hk := Nat.le_log_of_pow_le Nat.one_lt_two (show 2^18 ≤ n from hn)
    have hl := (label_le hk hj).trans_lt (limit _ hk).2.1
    have hu := (growth _ hk).trans (Nat.pow_log_le_self 2 (by omega : n ≠ 0))
    omega
  ext i
  constructor
  · intro hi
    obtain ⟨v,hv',rfl⟩ := mem_image.mp hi
    obtain ⟨h,hbad⟩ := mem_sdiff.mp hv'
    obtain ⟨hm',hs⟩ := mem_filter.mp (hv h)
    have hx := aux v h
    have hc : ¬ (n-label v).Prime := fun h => hbad (mem_filter.mpr ⟨hm',h⟩)
    let p := (n-label v).minFac
    have hp : p.Prime := Nat.minFac_prime (by omega : n-label v ≠ 1)
    have hl : z < p := (residue_iff (by omega) hx).mpr hs
    have hu : p^2 ≤ n-label v := Nat.minFac_sq_le_self (by omega) hc
    have he : label v % p = n % p :=
      (Nat.modEq_iff_dvd' (by omega : label v ≤ n)).mpr (Nat.minFac_dvd _)
    have ht : p ≤ y := by
      by_contra! hlt
      have := Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)
      omega
    exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl,ht⟩,hp⟩,
      mem_image.mpr ⟨v,mem_filter.mpr ⟨h,he,hu⟩,rfl⟩⟩
  · intro hi
    obtain ⟨p,hp,hg⟩ := mem_biUnion.mp hi
    obtain ⟨v,hv',rfl⟩ := mem_image.mp hg
    obtain ⟨h,he,hs⟩ := mem_filter.mp hv'
    have hx := aux v h
    have hd := (Nat.modEq_iff_dvd' (by omega : label v ≤ n)).mp he
    have hf := Nat.minFac_le_of_dvd (mem_filter.mp hp).2.two_le hd
    have hc := (loss_iff hx).mp ((Nat.pow_le_pow_left hf 2).trans hs)
    exact mem_image.mpr ⟨v,mem_sdiff.mpr ⟨h,fun h' => hc (mem_filter.mp h').2⟩,rfl⟩

theorem incremental {n m z y : ℕ} (hn : 262144 ≤ n) (hm : m = (Nat.log 2 n)^3)
    (hy : n ≤ y^2) (V : Finset ℕ) (comp : ℕ → ℕ) (hv : V ⊆ allowed n m z)
    {I J : Finset ℕ} (hs : medium z y = I ∪ J) :
    (damaged n m V comp).card = (coverage n V comp I).card +
      (coverage n V comp J \ coverage n V comp I).card := by
  rw [coverage_exact hn hm hy V comp hv,hs,coverage_union,union_comm,← card_sdiff_add_card,add_comm]

#print axioms odd_residue
#print axioms even_pair_pin
#print axioms coverage_exact
#print axioms incremental
end Josephus

open Finset
namespace Josephus
-- The mod-3/mod-5 wheel was suggested by the parallel GN54 refutation desk.
def wheel (r : ℕ) := (range 30).filter fun a =>
  a%2=1 ∧ a%3 ≠ 0 ∧ a%5 ≠ 0 ∧ a%3 ≠ r%3 ∧ a%5 ≠ r%5

def slots (r : ℕ) := (if r%3 = 0 then 2 else 1) * (if r%5 = 0 then 4 else 3)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
theorem wheel_size (r : ℕ) (hr : r < 30) : (wheel r).card = slots r := by
  have h : ∀ i : Fin 30, (wheel i.val).card = slots i.val := by decide
  exact h ⟨r,hr⟩

theorem wheel_mem {v n m z : ℕ} (hv : v ∈ allowed n m z)
    (hl : 7 ≤ label v) (hz : 5 ≤ z) : label v % 30 ∈ wheel (n%30) := by
  have hp : (label v).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  have h3 : label v % 3 ≠ 0 := by
    intro h
    have := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  have h5 : label v % 5 ≠ 0 := by
    intro h
    have := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  have hu := (mem_filter.mp hv).2
  have hu3 := hu 3 (Nat.mem_primesLE.mpr ⟨by omega,Nat.prime_three⟩)
  have hu5 := hu 5 (Nat.mem_primesLE.mpr ⟨hz,by norm_num⟩)
  apply mem_filter.mpr
  refine ⟨mem_range.mpr (Nat.mod_lt _ (by decide)),?_⟩
  simp only [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 30),
    Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 30), Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 30)]
  exact ⟨(odd_label _).2,h3,h5,hu3,hu5⟩

theorem wheel_prime {n m z p A : ℕ} {V : Finset ℕ} (comp : ℕ → ℕ)
    (hp : p.Prime) (hgt : 5 < p) (hz : 5 ≤ z) (hv : V ⊆ allowed n m z)
    (hb : ∀ v ∈ V, 7 ≤ label v ∧ label v ≤ A) :
    (reach n V comp p).card ≤ slots (n%30) * ((A-7)/(30*p)+1) := by
  have hc : Nat.Coprime 30 p := by
    rw [show 30 = 2*3*5 by rfl, Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_left]
    exact ⟨⟨(Nat.coprime_primes Nat.prime_two hp).mpr (by omega),
      (Nat.coprime_primes Nat.prime_three hp).mpr (by omega)⟩,
      (Nat.coprime_primes (by norm_num : Nat.Prime 5) hp).mpr (by omega)⟩
  let f := fun j => (label j % 30, (label j - 7)/(30*p))
  have hi : Set.InjOn f (↑(struck n V p) : Set ℕ) := by
    intro i h j h' he
    obtain ⟨ha,h1,_⟩ := mem_filter.mp h
    obtain ⟨hb',h2,_⟩ := mem_filter.mp h'
    have hh : label i ≡ label j [MOD 30*p] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨congrArg Prod.fst he,h1.trans h2.symm⟩
    have hi' := (hb i ha).1
    have hj' := (hb j hb').1
    have hs := Nat.ModEq.sub_right hi' hj' hh
    have hdiv : (label i - 7)/(30*p) = (label j - 7)/(30*p) := congrArg Prod.snd he
    have := (Nat.modEq_iff_eq_of_div_eq hdiv).mp hs
    exact label_injective (by omega)
  have hsub : (struck n V p).image f ⊆ wheel (n%30) ×ˢ range ((A-7)/(30*p)+1) := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    have hmem := (mem_filter.mp hj).1
    exact mem_product.mpr ⟨wheel_mem (hv hmem) (hb j hmem).1 hz,
      mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
        (Nat.sub_le_sub_right (hb j hmem).2 7)))⟩
  have hu := card_le_card hsub
  rw [card_image_of_injOn hi,card_product,card_range,wheel_size _ (Nat.mod_lt _ (by decide))] at hu
  exact card_image_le.trans hu

theorem wheel_joint {n m z A : ℕ} {V I : Finset ℕ} (comp : ℕ → ℕ)
    (hz : 5 ≤ z) (hv : V ⊆ allowed n m z) (ha : ∀ v ∈ V, label v ≤ A)
    (hp : ∀ p ∈ I, p.Prime ∧ z < p) :
    (coverage n V comp I).card ≤ 2 +
      ∑ p ∈ I, min ((A-3)/(2*p)+1) (slots (n%30) * ((A-7)/(30*p)+1)) := by
  classical
  let L := V.filter (fun v => label v < 7)
  let H := V.filter (fun v => 7 ≤ label v)
  have hsmall : (L.image comp).card ≤ 2 := by
    have hs : L.image label ⊆ ({3,5} : Finset ℕ) := by
      intro x hx
      obtain ⟨v,hv',rfl⟩ := mem_image.mp hx
      have := (mem_filter.mp hv').2
      obtain ⟨hp1,hp2⟩ := odd_label v
      simp only [mem_insert,mem_singleton]
      omega
    have hh := card_le_card hs
    rw [card_image_of_injective _ label_injective] at hh
    exact card_image_le.trans (hh.trans (by decide))
  have hsub : coverage n V comp I ⊆ L.image comp ∪ coverage n H comp I := by
    intro i hi
    obtain ⟨p,hp',hg⟩ := mem_biUnion.mp hi
    obtain ⟨v,hv',rfl⟩ := mem_image.mp hg
    obtain ⟨h,he,hs⟩ := mem_filter.mp hv'
    rcases lt_or_ge (label v) 7 with hl | hl
    · exact mem_union_left _ (mem_image.mpr ⟨v,mem_filter.mpr ⟨h,hl⟩,rfl⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨p,hp',
        mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_filter.mpr ⟨h,hl⟩,he,hs⟩,rfl⟩⟩)
  apply (card_le_card hsub).trans
  apply (card_union_le _ _).trans
  apply Nat.add_le_add hsmall
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro p h
  obtain ⟨hpr,hgt⟩ := hp p h
  have hH : H ⊆ V := filter_subset _ _
  apply le_min
  · exact per_prime comp hpr (by omega) (fun v h => ha v (hH h))
  · exact wheel_prime comp hpr (by omega) hz (hH.trans hv)
      (fun v h => ⟨(mem_filter.mp h).2,ha v (hH h)⟩)

#print axioms wheel_size
#print axioms wheel_joint
end Josephus

open Finset
namespace Josephus

theorem fresh_coverage (n : ℕ) (V : Finset ℕ) (comp : ℕ → ℕ) (J B : Finset ℕ) :
    coverage n V comp J \ B = coverage n (V.filter fun v => comp v ∉ B) comp J := by
  ext i
  simp only [coverage, reach, struck, mem_sdiff, mem_biUnion, mem_image, mem_filter]
  grind

/-- Common, early endpoint support for an entire arithmetic progression of inputs. -/
noncomputable def early (s m r : ℕ) := support m (induced m (allowed s m r))

theorem early_sub {s m r z w n : ℕ} (hr : r ≤ z) (hw : ∀ p ∈ Nat.primesLE r, p ∣ w)
    (hn : n ≡ s [MOD w]) :
    support m (induced m (allowed n m z)) ⊆ early s m r := by
  have hs : allowed n m z ⊆ allowed s m r := by
    intro i hi
    obtain ⟨hh,ha⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨hh,fun p hp he => ?_⟩
    obtain ⟨h1,h2⟩ := Nat.mem_primesLE.mp hp
    exact ha p (Nat.mem_primesLE.mpr ⟨h1.trans hr,h2⟩)
      (he.trans (hn.of_dvd (hw p hp)).symm)
  exact union_subset_union (image_mono _ (induced_mono m hs)) (image_mono _ (induced_mono m hs))

noncomputable def bucketLoad (X J : Finset ℕ) (s w t : ℕ) :=
  ∑ p ∈ J, (X.filter fun v => label v % p = (s+w*t) % p).card

/-- The maximum is outside the sum. No later sieve or component computation
    is required to tabulate this bound. -/
theorem bucket_max {s m r z w n N : ℕ} {V : Finset ℕ} (comp : ℕ → ℕ) (J B : Finset ℕ)
    (hr : r ≤ z) (hw : ∀ p ∈ Nat.primesLE r, p ∣ w)
    (hv : V ⊆ support m (induced m (allowed n m z)))
    (ht : ∃ t < N, n = s + w*t) :
    (coverage n V comp J \ B).card ≤ (range N).sup (bucketLoad (early s m r) J s w) := by
  obtain ⟨t,ht,rfl⟩ := ht
  have hn : s+w*t ≡ s [MOD w] := by simp [Nat.ModEq,Nat.add_mul_mod_self_left]
  have he := hv.trans (early_sub hr hw hn)
  rw [fresh_coverage]
  apply le_trans _ (Finset.le_sup (f := bucketLoad (early s m r) J s w) (mem_range.mpr ht))
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro p _
  apply card_image_le.trans
  apply card_le_card
  intro v hv'
  obtain ⟨h,ha,_⟩ := mem_filter.mp hv'
  exact mem_filter.mpr ⟨he (mem_filter.mp h).1,ha⟩

theorem joint_tree_bound {s m r z w n N y : ℕ} (T : Finset ℕ) (E : ℕ → Finset ℕ)
    (comp : ℕ → ℕ) (I J : Finset ℕ)
    (hn : 262144 ≤ n) (hm : m = (Nat.log 2 n)^3) (hm2 : 2 ≤ m)
    (hy : n ≤ y^2) (hs : medium z y = I ∪ J)
    (hr : r ≤ z) (hw : ∀ p ∈ Nat.primesLE r, p ∣ w)
    (ht : ∃ t < N, n = s + w*t)
    (he : ∀ i ∈ T, E i ⊆ Icc 1 m)
    (hc : ∀ i ∈ T, ∀ v ∈ support m (E i), comp v = i)
    (hd : (↑T : Set ℕ).PairwiseDisjoint E) (hne : ∀ i ∈ T, (E i).Nonempty)
    (ha : verts m T E ⊆ allowed n m z) :
    T.card ≤ (wins n m).card + ((coverage n (verts m T E) comp I).card +
      (range N).sup (bucketLoad (early s m r) J s w)) := by
  have hu : verts m T E ⊆ support m (induced m (allowed n m z)) := by
    intro v hv
    obtain ⟨i,hi,hv'⟩ := mem_biUnion.mp hv
    have hh : E i ⊆ induced m (allowed n m z) := by
      intro c h
      exact mem_filter.mpr ⟨he i hi h,
        ha (mem_biUnion.mpr ⟨i,hi,mem_union_left _ (mem_image.mpr ⟨c,h,rfl⟩)⟩),
        ha (mem_biUnion.mpr ⟨i,hi,mem_union_right _ (mem_image.mpr ⟨c,h,rfl⟩)⟩)⟩
    exact union_subset_union (image_mono _ hh) (image_mono _ hh) hv'
  have h := component_count n hm2 T E comp he hc hd hne
  rw [incremental hn hm hy _ comp ha hs] at h
  exact h.trans (Nat.add_le_add_left (Nat.add_le_add_left (bucket_max comp J _ hr hw hu ht) _) _)

#print axioms fresh_coverage
#print axioms early_sub
#print axioms bucket_max
#print axioms joint_tree_bound
end Josephus

open Finset
namespace Josephus

set_option maxHeartbeats 800000 in
theorem short_span {k : ℕ} (hk : 50 ≤ k) : bound k < 2 * preCut k := by
  by_cases h : 64 ≤ k
  · have hu := (preCut_range h).1
    have hb : 0 < bound k := Nat.succ_pos _
    omega
  interval_cases k <;> decide

theorem one_from_fifty {k n p : ℕ} {V : Finset ℕ} (comp : ℕ → ℕ)
    (hk : 50 ≤ k) (hp : p.Prime) (hz : preCut k < p) (hv : V ⊆ range (k^3)) :
    (reach n V comp p).card ≤ 1 := by
  have hl := short_span hk
  have h2 := (limit k (by omega)).1
  have h := per_prime (n := n) comp hp (by omega)
    (fun v h => label_le (k := k) (by omega) (mem_range.mp (hv h)))
  rwa [Nat.div_eq_of_lt (by omega : (bound k - 3) < 2*p)] at h

set_option maxHeartbeats 800000 in
theorem six_span {k : ℕ} (hk : 45 ≤ k) : bound k < 6 * preCut k := by
  by_cases h : 50 ≤ k
  · have := short_span h
    omega
  interval_cases k <;> decide

theorem one_from_fortyfive {k n p : ℕ} {V : Finset ℕ} (comp : ℕ → ℕ)
    (hk : 45 ≤ k) (hp : p.Prime) (hz : preCut k < p)
    (hn : n % 3 ≠ 0) (hv : V ⊆ allowed n (k^3) (preCut k))
    (hn3 : ∀ v ∈ V, 3 < label v) :
    (reach n V comp p).card ≤ 1 := by
  have hs := six_span hk
  have h2 := (limit k (by omega)).1
  have hZ : 2^2 ≤ preCut k := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 2 ≤ (2*(k+1)+4)/5)
  have hc : Nat.Coprime 6 p := Nat.coprime_mul_iff_left (m := 2) (n := 3) |>.mpr
    ⟨(Nat.coprime_primes Nat.prime_two hp).mpr (by omega),
      (Nat.coprime_primes Nat.prime_three hp).mpr (by omega)⟩
  have aux (i : ℕ) (hi : i ∈ V) : label i < 6*p ∧ label i%3 ≠ 0 ∧ label i%3 ≠ n%3 := by
    have hu := label_le (k := k) (by omega) (mem_range.mp (mem_filter.mp (hv hi)).1)
    have h3 : 3 ∈ Nat.primesLE (preCut k) := Nat.mem_primesLE.mpr ⟨by omega,Nat.prime_three⟩
    refine ⟨by omega,?_, (mem_filter.mp (hv hi)).2 3 h3⟩
    intro he
    have hpr : (label i).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
    have := (Nat.dvd_prime hpr).mp (Nat.dvd_of_mod_eq_zero he)
    have := hn3 i hi
    omega
  apply card_image_le.trans
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨hi',he,_⟩ := mem_filter.mp hi
  obtain ⟨hj',hf,_⟩ := mem_filter.mp hj
  obtain ⟨hu,ha,hb⟩ := aux i hi'
  obtain ⟨hu',ha',hb'⟩ := aux j hj'
  have h6 : label i ≡ label j [MOD 6] := by
    refine (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 2 3)).mp
      ⟨(odd_label i).2.trans (odd_label j).2.symm,?_⟩
    rw [Nat.ModEq]
    by_cases hf' : n%3=1 <;> omega
  have h := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨h6,he.trans hf.symm⟩
  exact label_injective (by simpa only [Nat.ModEq,Nat.mod_eq_of_lt hu,Nat.mod_eq_of_lt hu'] using h)

#print axioms one_from_fifty
#print axioms one_from_fortyfive
end Josephus

open Finset
namespace Josephus

noncomputable def activeOn (n m : ℕ) (Q : Finset ℕ) :=
  support m (induced m ((range m).filter fun i => ∀ p ∈ Q, label i % p ≠ n % p))

noncomputable def disrupted (n m : ℕ) (U : Finset ℕ) (edge : ℕ → ℕ) (p : ℕ) :=
  U.filter fun i => label (pos (edge i) 0 m) % p = n % p ∨
    label (pos (edge i) 1 m) % p = n % p

noncomputable def marked (n : ℕ) (X J : Finset ℕ) :=
  J.biUnion (struck n X)

/-- An obstruction to bounding the number of damaged trees by the number of
    marked endpoints surviving a coarse presieve. Each i in U has a fixed
    incident witness edge. A new sieving prime must touch a witness to remove it. -/
theorem sparse_obstruction {n m b L : ℕ} {U J Q P : Finset ℕ} (edge : ℕ → ℕ)
    (hm2 : 2 ≤ m) (he : ∀ i ∈ U, edge i ∈ Icc 1 m ∧
      (pos (edge i) 0 m = i ∨ pos (edge i) 1 m = i))
    (hh : ∀ i ∈ U, ∃ p ∈ J, label i % p = n % p ∧ p^2 ≤ n-label i)
    (hQ : Q ⊆ P) (hb : Q.card ≤ b) :
    U.card ≤ (marked n (activeOn n m Q) J).card + b*L +
      ∑ p ∈ P, ((disrupted n m U edge p).card - L) := by
  let f := disrupted n m U edge
  have hs : U ⊆ marked n (activeOn n m Q) J ∪ Q.biUnion f := by
    intro i hi
    by_cases hd : i ∈ Q.biUnion f
    · exact mem_union_right _ hd
    have hu (p : ℕ) (hp : p ∈ Q) : label (pos (edge i) 0 m) % p ≠ n % p ∧
        label (pos (edge i) 1 m) % p ≠ n % p := by
      have h : i ∉ f p := fun h => hd (mem_biUnion.mpr ⟨p,hp,h⟩)
      simp only [f,disrupted,mem_filter,hi,true_and,not_or] at h
      exact h
    obtain ⟨hc,hor⟩ := he i hi
    have ha : i ∈ activeOn n m Q := by
      by_cases hm : 2 ≤ m
      · obtain ⟨hx,hy,_⟩ := positions (edge i) m hm
        have hc' : edge i ∈ induced m ((range m).filter fun i => ∀ p ∈ Q, label i % p ≠ n % p) :=
          mem_filter.mpr ⟨hc,mem_filter.mpr ⟨mem_range.mpr hx,fun p hp => (hu p hp).1⟩,
            mem_filter.mpr ⟨mem_range.mpr hy,fun p hp => (hu p hp).2⟩⟩
        exact hor.elim (fun h => mem_union_left _ (mem_image.mpr ⟨_,hc',h⟩))
          (fun h => mem_union_right _ (mem_image.mpr ⟨_,hc',h⟩))
      · exact False.elim (hm hm2)
    obtain ⟨p,hp,ha',hb'⟩ := hh i hi
    exact mem_union_left _ (mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨ha,ha',hb'⟩⟩)
  have hcost : (Q.biUnion f).card ≤ b*L + ∑ p ∈ P, ((f p).card - L) := by
    calc
      _ ≤ ∑ p ∈ Q, (f p).card := card_biUnion_le
      _ ≤ ∑ p ∈ Q, (L + ((f p).card - L)) := sum_le_sum fun _ _ => by omega
      _ = Q.card*L + ∑ p ∈ Q, ((f p).card - L) := by simp [sum_add_distrib]
      _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_right _ hb)
        (sum_le_sum_of_subset_of_nonneg hQ fun _ _ _ => Nat.zero_le _)
  rw [Nat.add_assoc]
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left hcost _))

#print axioms sparse_obstruction
end Josephus

open Finset
namespace Josephus

/-- At the critical levels there are only two possible odd residues
    modulo 6 after excluding n modulo 3, including the exceptional label 3. -/
theorem two_from_fortyfive {k n p : ℕ} {V : Finset ℕ} (comp : ℕ → ℕ)
    (hk : 45 ≤ k) (hp : p.Prime) (hz : preCut k < p)
    (hv : V ⊆ allowed n (k^3) (preCut k)) :
    (reach n V comp p).card ≤ 2 := by
  have hZ : 2^2 ≤ preCut k := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    (by omega : 2 ≤ (2*(k+1)+4)/5)
  have hc : Nat.Coprime 6 p := Nat.coprime_mul_iff_left (m := 2) (n := 3) |>.mpr
    ⟨(Nat.coprime_primes Nat.prime_two hp).mpr (by omega),
      (Nat.coprime_primes Nat.prime_three hp).mpr (by omega)⟩
  let f := fun i => label i % 3
  have aux (i : ℕ) (h : i ∈ V) : label i < 6*p := by
    have hu := label_le (k := k) (by omega) (mem_range.mp (mem_filter.mp (hv h)).1)
    have := six_span hk
    omega
  have hinj : Set.InjOn f (↑(struck n V p) : Set ℕ) := by
    intro i hi j hj he
    obtain ⟨hi',he1,_⟩ := mem_filter.mp hi
    obtain ⟨hj',he2,_⟩ := mem_filter.mp hj
    have h6 : label i ≡ label j [MOD 6] :=
      (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 2 3)).mp
        ⟨(odd_label i).2.trans (odd_label j).2.symm,he⟩
    have h := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨h6,he1.trans he2.symm⟩
    exact label_injective (by simpa only [Nat.ModEq,Nat.mod_eq_of_lt (aux i hi'),Nat.mod_eq_of_lt (aux j hj')] using h)
  have hsub : (struck n V p).image f ⊆ (range 3).erase (n%3) := by
    intro x h
    obtain ⟨v,hv',rfl⟩ := mem_image.mp h
    have h3 : 3 ∈ Nat.primesLE (preCut k) := Nat.mem_primesLE.mpr ⟨by omega,Nat.prime_three⟩
    exact mem_erase.mpr ⟨(mem_filter.mp (hv (mem_filter.mp hv').1)).2 3 h3,
      mem_range.mpr (Nat.mod_lt _ (by decide))⟩
  have hh := card_le_card hsub
  rw [card_image_of_injOn hinj,card_erase_of_mem (mem_range.mpr (Nat.mod_lt n (by decide : 0<3))),
    card_range] at hh
  exact card_image_le.trans hh

/-- This interface accepts the parallel desk's independent seat_range theorem. -/
theorem one_from_fortyseven_of_labels
    (hspan : ∀ {k v : ℕ}, k ≤ 49 → v < k^3 → Nat.nth Nat.Prime (v+1) ≤ 2^21)
    {k n p : ℕ} {V : Finset ℕ} (comp : ℕ → ℕ)
    (hk : 47 ≤ k) (hp : p.Prime) (hz : preCut k < p) (hv : V ⊆ range (k^3)) :
    (reach n V comp p).card ≤ 1 := by
  by_cases h : 50 ≤ k
  · exact one_from_fifty comp h hp hz hv
  have hz' : 2^20 ≤ preCut k := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    (by omega : 20 ≤ (2*(k+1)+4)/5)
  have hu : ∀ i ∈ V, label i ≤ 2^21 := fun i hi =>
    hspan (k := k) (by omega) (mem_range.mp (hv hi))
  have hh := per_prime (n := n) comp hp (by omega) hu
  rwa [Nat.div_eq_of_lt (by omega : (2^21 - 3) < 2*p)] at hh

#print axioms two_from_fortyfive
#print axioms one_from_fortyseven_of_labels
end Josephus

-- Contributed by GN54 josephus-refute, Range47.lean, source hash checked by joint_merge.py.

open Nat Finset
namespace Range47
theorem local_weight (t d : ℕ) :
    12*t/d + t/d ≤ 1 + 6*t/d + 4*t/d + 3*t/d := by
  have aux (j : ℕ) : 12*t/d/j = 12*t/j/d := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm d j]
  have h1 := aux 12
  have h2 := aux 2
  have h3 := aux 3
  have h4 := aux 4
  rw [show 12*t/12=t by omega] at h1
  rw [show 12*t/2=6*t by omega] at h2
  rw [show 12*t/3=4*t by omega] at h3
  rw [show 12*t/4=3*t by omega] at h4
  generalize 12*t/d = x at *
  omega

theorem ratio (t : ℕ) :
    (12*t)! * t ! ≤ lcmUpto (12*t) * (6*t)! * (4*t)! * (3*t)! := by
  have hpos := lcmUpto_pos (12*t)
  apply Nat.le_of_dvd (by positivity)
  rw [← factorization_prime_le_iff_dvd (by positivity) (by positivity)]
  intro p hp
  let b := Nat.log p (12*t)+1
  have hh (a : ℕ) (ha : a ≤ 12*t) : Nat.log p a < b :=
    Nat.lt_succ_of_le (Nat.log_mono_right ha)
  have hl := lcmUpto_ne_zero (12*t)
  rw [Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (a:=lcmUpto (12*t) * (6*t)! * (4*t)!) (by positivity) (by positivity),
      Nat.factorization_mul (a:=lcmUpto (12*t) * (6*t)!) (by positivity) (by positivity),
      Nat.factorization_mul hl (by positivity)]
  simp only [Finsupp.add_apply, factorization_lcmUpto _ hp,
    factorization_factorial hp (hh (12*t) le_rfl),factorization_factorial hp (hh t (by omega)),
    factorization_factorial hp (hh (6*t) (by omega)),factorization_factorial hp (hh (4*t) (by omega)),
    factorization_factorial hp (hh (3*t) (by omega))]
  have h := sum_le_sum (s:=Ico 1 b) (fun i _ => local_weight t (p^i))
  simp only [sum_add_distrib,sum_const,smul_eq_mul,mul_one,Nat.card_Ico] at h
  exact h

theorem split_choose (m n a b : ℕ) :
    m.choose a * n.choose b ≤ (m+n).choose (a+b) := by
  rw [add_choose_eq]
  exact single_le_sum (f:=fun ij : ℕ × ℕ => m.choose ij.1 * n.choose ij.2)
    (fun _ _ => Nat.zero_le _) (mem_antidiagonal.mpr (rfl : a+b=a+b) : (a,b) ∈ antidiagonal (a+b))

theorem blocks (b : ℕ) : 5^(6*b) ≤ (3*(6*b)).choose (6*b) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [mul_add,mul_one,mul_add,pow_add]
    exact (Nat.mul_le_mul ih (by decide : 5^6 ≤ (3*6 : ℕ).choose 6)).trans (split_choose _ _ _ _)

theorem improved (t : ℕ) :
    (12*t).choose (6*t) * (3*t).choose t ≤ lcmUpto (12*t) := by
  have h1 := add_choose_mul_factorial_mul_factorial (6*t) (6*t)
  have h2 := add_choose_mul_factorial_mul_factorial (4*t) (2*t)
  have h3 := add_choose_mul_factorial_mul_factorial (2*t) t
  have h4 := split_choose (3*t) (3*t) t t
  rw [show 6*t+6*t=12*t by omega] at h1
  rw [show 4*t+2*t=6*t by omega] at h2
  rw [show 2*t+t=3*t by omega] at h3
  rw [show 3*t+3*t=6*t by omega,show t+t=2*t by omega] at h4
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (6*t)! * (4*t)! * (3*t)!)
  calc
    _ = (12*t).choose (6*t) * (6*t)! * (((3*t).choose t * (3*t).choose t) * (4*t)! * (2*t)!) * t ! := by
      rw [← h3]
      ring
    _ ≤ (12*t).choose (6*t) * (6*t)! * ((6*t).choose (2*t) * (4*t)! * (2*t)!) * t ! := by gcongr
    _ = (12*t)! * t ! := by rw [h2,h1]
    _ ≤ _ := by simpa only [mul_assoc] using ratio t


theorem raised (b : ℕ) (hb : 0 < b) :
    2^(171*b) ≤ (6*(12*b))*lcmUpto (12*(12*b)) := by
  have h1 := four_pow_lt_mul_centralBinom (6*(12*b)) (by omega)
  rw [centralBinom_eq_two_mul_choose,show 2*(6*(12*b))=12*(12*b) by omega] at h1
  have h2 := blocks (2*b)
  rw [show 6*(2*b)=12*b by omega] at h2
  have h3 : 2^(27*b) ≤ 5^(12*b) := by
    rw [show 27*b=9*(3*b) by omega,show 12*b=4*(3*b) by omega,pow_mul 2 9 (3*b),pow_mul 5 4 (3*b)]
    exact Nat.pow_le_pow_left (by decide : 2^9 ≤ 5^4) _
  rw [show 171*b=2*(6*(12*b))+27*b by omega,pow_add,pow_mul]
  refine (Nat.mul_le_mul h1.le (h3.trans h2)).trans ?_
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (improved _)

theorem lower_pi (b : ℕ) (hb : 0 < b) (hcap : 12*(12*b) ≤ 2^21) :
    171*b ≤ 21 + (12*(12*b)).primeCounting * 21 := by
  have hx := raised b hb
  have hpos := lcmUpto_pos (12*(12*b))
  have hlog := Real.log_le_log (by positivity : (0:ℝ)<(2:ℝ)^(171*b))
    (show (2:ℝ)^(171*b) ≤ ((6*(12*b) : ℕ):ℝ) * ((lcmUpto (12*(12*b)) : ℕ):ℝ)
     by exact_mod_cast hx)
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
      ← Chebyshev.psi_eq_log_lcmUpto] at hlog
  have hu : Real.log ((12*(12*b):ℕ):ℝ) ≤ (21:ℝ)*Real.log 2 := by
    have h := Real.log_le_log (by positivity : (0:ℝ)<((12*(12*b):ℕ):ℝ))
      (show ((12*(12*b):ℕ):ℝ) ≤ (2:ℝ)^21 by exact_mod_cast hcap)
    rw [Real.log_pow] at h
    norm_num at h
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using h
  have hv := Real.log_le_log (by positivity : (0:ℝ)<((6*(12*b):ℕ):ℝ))
      (show ((6*(12*b):ℕ):ℝ) ≤ ((12*(12*b):ℕ):ℝ) by exact_mod_cast (by omega : 6*(12*b)≤12*(12*b)))
  have hpsi := Chebyshev.psi_le_primeCounting_mul_log (12*(12*b))
  have h := hlog.trans (add_le_add (hv.trans hu) (hpsi.trans (mul_le_mul_of_nonneg_left hu (by positivity))))
  rw [← mul_assoc, ← add_mul] at h
  have hle := le_of_mul_le_mul_right h (Real.log_pos (by norm_num : (1:ℝ)<2))
  exact_mod_cast hle

theorem count : 49^3 < Nat.primeCounting (2^21) := by
  have h := lower_pi 14563 (by decide) (by decide)
  have hm := Nat.monotone_primeCounting (by decide : 12*(12*14563) ≤ 2^21)
  omega

theorem seat_range {k v : ℕ} (hk : k ≤ 49) (hv : v < k^3) :
    Nat.nth Nat.Prime (v+1) ≤ 2^21 := by
  by_contra! h
  have h1 := Nat.monotone_primeCounting' (show 2^21+1 ≤ Nat.nth Nat.Prime (v+1) from h)
  rw [← Nat.primeCounting_eq_primeCounting'_succ, Nat.primeCounting'_nth_eq] at h1
  have h2 := Nat.pow_le_pow_left hk 3
  have h3 := count
  omega

#print axioms seat_range


noncomputable def value (v : ℕ) := Nat.nth Nat.Prime (v+1)

theorem singleton_47_49 {k n p : ℕ} (hk : 47 ≤ k) (hu : k ≤ 49)
    (hpp : Nat.Prime p) (hp : 2^((2*(k+1)+4)/5) < p) (V : Finset ℕ) (hV : V ⊆ range (k^3)) (t : ℕ → ℕ) :
    ((V.filter fun v => value v % p = n % p).image t).card ≤ 1 := by
  have hz : 2^21 ≤ 2*p := by
    have h : (2:ℕ)^20 ≤ 2^((2*(k+1)+4)/5) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have limits (v : ℕ) (hv : v ∈ V) :
      3 ≤ value v ∧ value v ≤ 2^21 ∧ value v % 2 = 1 := by
    have hx : v+1+2 ≤ value v := Nat.add_two_le_nth_prime _
    have hy : (value v).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
    exact ⟨by omega,seat_range hu (mem_range.mp (hV hv)),hy.eq_two_or_odd.resolve_left (by omega)⟩
  apply card_image_le.trans
  apply Finset.card_le_one.mpr
  intro a ha b hb
  obtain ⟨ha,hea⟩ := mem_filter.mp ha
  obtain ⟨hb,heb⟩ := mem_filter.mp hb
  obtain ⟨la,ua,oa⟩ := limits a ha
  obtain ⟨lb,ub,ob⟩ := limits b hb
  have hc : Nat.Coprime 2 p := by
    exact (Nat.coprime_primes Nat.prime_two hpp).mpr (by omega)
  have he : value a ≡ value b [MOD 2*p] :=
    (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨oa.trans ob.symm,hea.trans heb.symm⟩
  have eq := he.eq_of_lt_of_lt (by omega) (by omega)
  have ha' := congrArg Nat.primeCounting' eq
  unfold value at ha'
  rw [Nat.primeCounting'_nth_eq,Nat.primeCounting'_nth_eq] at ha'
  omega

#print axioms singleton_47_49
end Range47

open Finset
namespace Josephus
theorem one_from_fortyseven {k n p : ℕ} {V : Finset ℕ} (comp : ℕ → ℕ)
    (hk : 47 ≤ k) (hp : p.Prime) (hz : preCut k < p) (hv : V ⊆ range (k^3)) :
    (reach n V comp p).card ≤ 1 :=
  one_from_fortyseven_of_labels Range47.seat_range comp hk hp hz hv

noncomputable def firstHits (n : ℕ) (V : Finset ℕ) (comp : ℕ → ℕ) (I : Finset ℕ) (p : ℕ) :=
  reach n V comp p \ coverage n V comp (I.filter fun q => q < p)

theorem first_partition (n : ℕ) (V : Finset ℕ) (comp : ℕ → ℕ) (I : Finset ℕ) :
    (coverage n V comp I).card = ∑ p ∈ I, (firstHits n V comp I p).card := by
  let f := firstHits n V comp I
  have hub : coverage n V comp I = I.biUnion f := by
    ext i
    constructor
    · intro hi
      let J := I.filter fun p => i ∈ reach n V comp p
      obtain ⟨p,hp,hi'⟩ := mem_biUnion.mp hi
      have hj : J.Nonempty := ⟨p,mem_filter.mpr ⟨hp,hi'⟩⟩
      obtain ⟨ha,hb⟩ := mem_filter.mp (J.min'_mem hj)
      refine mem_biUnion.mpr ⟨_,ha,mem_sdiff.mpr ⟨hb,?_⟩⟩
      intro h
      obtain ⟨q,hq,hq'⟩ := mem_biUnion.mp h
      obtain ⟨hq,hlt⟩ := mem_filter.mp hq
      exact (not_lt.mpr (J.min'_le q (mem_filter.mpr ⟨hq,hq'⟩))) hlt
    · intro hi
      obtain ⟨p,hp,hf⟩ := mem_biUnion.mp hi
      exact mem_biUnion.mpr ⟨p,hp,(mem_sdiff.mp hf).1⟩
  have hd : (↑I : Set ℕ).PairwiseDisjoint f := by
    intro p hp q hq hne
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
    obtain ⟨hy,hy'⟩ := mem_sdiff.mp hy
    rcases lt_or_gt_of_ne hne with h|h
    · exact hy' (mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨hp,h⟩,hx⟩)
    · exact hx' (mem_biUnion.mpr ⟨q,mem_filter.mpr ⟨hq,h⟩,hy⟩)
  rw [hub,card_biUnion hd]

theorem first_count {k n : ℕ} {V I : Finset ℕ} (comp : ℕ → ℕ)
    (hk : 47 ≤ k) (hp : ∀ p ∈ I, p.Prime ∧ preCut k < p) (hv : V ⊆ range (k^3)) :
    (coverage n V comp I).card =
      (I.filter fun p => (firstHits n V comp I p).Nonempty).card := by
  have hsum (S : Finset ℕ) : S.card = ∑ _i ∈ S, (1 : ℕ) := by simp
  rw [first_partition,hsum (I.filter fun p => (firstHits n V comp I p).Nonempty),sum_filter]
  apply sum_congr rfl
  intro p h
  have hu : (firstHits n V comp I p).card ≤ 1 :=
    (card_le_card sdiff_subset).trans (one_from_fortyseven comp hk (hp p h).1 (hp p h).2 hv)
  split_ifs with hne
  · have := card_pos.mpr hne
    omega
  · exact card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hne)

#print axioms one_from_fortyseven
#print axioms first_partition
#print axioms first_count
end Josephus

open Finset
namespace Josephus

/-- The edges wholly inside B have both endpoints charged, hence a rebate.
    Edges are always indexed by steps, including parallel edges. -/
theorem exact_rebate {m : ℕ} {F : Finset ℕ} (A : Finset ℕ) (hf : F ⊆ Icc 1 m) :
    let B := support m F \ A
    F.card + (F ∩ induced m B).card =
      (F ∩ induced m A).card + ∑ v ∈ B, degree m F v := by
  intro B
  let L := F.filter (fun c => pos c 0 m ∈ B)
  let R := F.filter (fun c => pos c 1 m ∈ B)
  have hsub : L ∪ R ⊆ F := union_subset (filter_subset _ _) (filter_subset _ _)
  have hbad : F ∩ induced m B = L ∩ R := by
    ext c
    simp only [L,R,induced,mem_filter,mem_inter]
    exact ⟨fun h => ⟨⟨h.1,h.2.2.1⟩,h.1,h.2.2.2⟩,
      fun h => ⟨h.1.1,hf h.1.1,h.1.2,h.2.2⟩⟩
  have hgood : F ∩ induced m A = F \ (L ∪ R) := by
    ext c
    by_cases hc : c ∈ F
    · have h0 : pos c 0 m ∈ support m F := mem_union_left _ (mem_image.mpr ⟨c,hc,rfl⟩)
      have h1 : pos c 1 m ∈ support m F := mem_union_right _ (mem_image.mpr ⟨c,hc,rfl⟩)
      simp [induced,B,L,R,hc,hf hc,h0,h1]
    · simp [induced,L,R,hc]
  rw [incidence,hbad,hgood]
  change F.card + (L ∩ R).card = (F \ (L ∪ R)).card + (L.card + R.card)
  have := card_sdiff_add_card_eq_card hsub
  have := card_union_add_card_inter L R
  omega

theorem leaf_rebate {m : ℕ} {F : Finset ℕ} (A : Finset ℕ) (hf : F ⊆ Icc 1 m)
    (hmat : ∀ v ∈ support m F \ A, degree m F v ≤ 1) :
    let B := support m F \ A
    F.card + (F ∩ induced m B).card = (F ∩ induced m A).card + B.card := by
  intro B
  have hdeg (v : ℕ) (hv : v ∈ B) : degree m F v = 1 := by
    apply le_antisymm (hmat v hv)
    have hs := (mem_sdiff.mp hv).1
    unfold degree
    rcases mem_union.mp hs with h|h
    · obtain ⟨c,hc,he⟩ := mem_image.mp h
      exact le_trans (card_pos.mpr ⟨c,mem_filter.mpr ⟨hc,he⟩⟩ : 0 <
        (F.filter fun d => pos d 0 m = v).card) (Nat.le_add_right _ _)
    · obtain ⟨c,hc,he⟩ := mem_image.mp h
      exact le_trans (card_pos.mpr ⟨c,mem_filter.mpr ⟨hc,he⟩⟩ : 0 <
        (F.filter fun d => pos d 1 m = v).card) (Nat.le_add_left _ _)
  have hh : (∑ v ∈ B, degree m F v) = B.card := by
    rw [sum_congr rfl hdeg]
    simp
  exact (exact_rebate A hf).trans (congrArg (_ + ·) hh)

theorem matching_rebate {m : ℕ} {F : Finset ℕ} (A : Finset ℕ) (hf : F ⊆ Icc 1 m)
    (hmat : IsMatching m F) :
    let B := support m F \ A
    F.card + (F ∩ induced m B).card = (F ∩ induced m A).card + B.card :=
  leaf_rebate A hf (fun v _ => hmat v)

/-- Recredit all surviving edges, even in blocks where the endpoints are
    only partially prime. The credit can use any verified subset of doubles. -/
theorem pack_rebate {m n : ℕ} (hm : 2 ≤ m) (T : Finset ℕ) (E D : ℕ → Finset ℕ)
    (he : ∀ i ∈ T, E i ⊆ Icc 1 m)
    (hd : (↑T : Set ℕ).PairwiseDisjoint E)
    (hdbl : ∀ i ∈ T, D i ⊆ E i ∩ induced m (support m (E i) \ chosen n m)) :
    (∑ i ∈ T, ((E i).card + (D i).card -
      ∑ v ∈ support m (E i) \ chosen n m, degree m (E i) v)) ≤ (wins n m).card := by
  rw [wins_induced n hm]
  let G := fun i => E i ∩ induced m (chosen n m)
  have hg : (↑T : Set ℕ).PairwiseDisjoint G := by
    intro i hi j hj hne
    exact (hd hi hj hne).mono inter_subset_left inter_subset_left
  calc
    _ ≤ ∑ i ∈ T, (G i).card := by
      apply sum_le_sum
      intro i hi
      apply Nat.sub_le_iff_le_add.mpr
      exact (Nat.add_le_add_left (card_le_card (hdbl i hi)) _).trans_eq (exact_rebate (chosen n m) (he i hi))
    _ ≤ _ := by
      rw [← card_biUnion hg]
      exact card_le_card (biUnion_subset.mpr fun i _ => inter_subset_right)

#print axioms exact_rebate
#print axioms leaf_rebate
#print axioms matching_rebate
#print axioms pack_rebate
end Josephus

open Finset
namespace Josephus

theorem seat_cap_47 {k i : ℕ} (hk : 47 ≤ k) (hi : i < k^3) : label i ≤ 2 * preCut k := by
  by_cases hh : 50 ≤ k
  · exact (label_le (by omega) hi).trans (short_span hh).le
  have hz : 2^20 ≤ preCut k := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    (by omega : 20 ≤ (2*(k+1)+4)/5)
  exact (Range47.seat_range (k := k) (by omega) hi).trans (by omega)

def Decomp (n k i p q : ℕ) : Prop :=
  i < k^3 ∧ p.Prime ∧ q.Prime ∧ preCut k < p ∧ p ≤ q ∧ n = label i + p*q

theorem get_decomp {k n i : ℕ} (hk : 47 ≤ k) (hn : 2^k ≤ n ∧ n < 2^(k+1))
    (hi : i ∈ allowed n (k^3) (preCut k) \ chosen n (k^3)) :
    ∃ p q, Decomp n k i p q := by
  obtain ⟨hm,hbad⟩ := mem_sdiff.mp hi
  obtain ⟨hr,hs⟩ := mem_filter.mp hm
  have hu := (label_le (by omega) (mem_range.mp hr)).trans_lt (limit k (by omega)).2.1
  have hg := (growth k (by omega)).trans hn.1
  have hx : n-label i < preCut k ^3 := by
    apply (Nat.sub_le _ _).trans_lt
    apply hn.2.trans_le
    rw [preCut,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hnp : ¬ (n-label i).Prime := fun h => hbad (mem_filter.mpr ⟨hr,h⟩)
  obtain ⟨p,q,hp,hq,hz,hpq,he⟩ := (two_factors (by omega : 2 ≤ n-label i) hx
    ((residue_iff (by omega) (by omega)).mpr hs)).mp hnp
  exact ⟨p,q,mem_range.mp hr,hp,hq,hz,hpq,by omega⟩

theorem common_factor_47 {k n i j p : ℕ} (hk : 47 ≤ k) (hp : p.Prime)
    (hz : preCut k < p) (hi : i < k^3) (hj : j < k^3)
    (ha : n % p = label i % p) (hb : n % p = label j % p) : i = j := by
  have hz0 : 2^20 ≤ preCut k := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    (by omega : 20 ≤ (2*(k+1)+4)/5)
  have h1 := seat_cap_47 hk hi
  have h2 := seat_cap_47 hk hj
  have hc := (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
  have he := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
    ⟨(odd_label i).2.trans (odd_label j).2.symm,ha.symm.trans hb⟩
  exact label_injective (he.eq_of_lt_of_lt (by omega) (by omega))

/-- For two simultaneous losses, the larger small factor times the
    larger cofactor exceeds the input, and the cofactors run backwards. -/
theorem cross_order {k n i j p q r s : ℕ} (hk : 47 ≤ k)
    (hi : Decomp n k i p q) (hj : Decomp n k j r s) (hlt : p < r) :
    n < r*q ∧ s < q := by
  obtain ⟨hi,hp,_,hz,hpq,he⟩ := hi
  obtain ⟨_,hr,_,_,_,hf⟩ := hj
  have hz0 : 2^20 ≤ preCut k := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    (by omega : 20 ≤ (2*(k+1)+4)/5)
  have ha := seat_cap_47 hk hi
  obtain ⟨a,ha'⟩ := hp.odd_of_ne_two (by omega)
  obtain ⟨b,hb'⟩ := hr.odd_of_ne_two (by omega)
  have hx := Nat.mul_le_mul_right q (by omega : p+2 ≤ r)
  rw [add_mul] at hx
  have hl : n < r*q := by omega
  exact ⟨hl,lt_of_not_ge (fun h => by have := Nat.mul_le_mul_left r h; omega)⟩

theorem cross_pin {k n n' i j p q r s : ℕ} (hk : 47 ≤ k)
    (hn : 2^k ≤ n ∧ n < 2^(k+1)) (hn' : 2^k ≤ n' ∧ n' < 2^(k+1))
    (hi : Decomp n k i p q) (hj : Decomp n k j r s) (hlt : p < r)
    (ha : n' % q = label i % q) (hb : n' % r = label j % r) : n = n' := by
  obtain ⟨hx,hy⟩ := cross_order hk hi hj hlt
  obtain ⟨_,_,hq,_,_,he⟩ := hi
  obtain ⟨_,hr,_,_,hrs,hf⟩ := hj
  have hc := (Nat.coprime_primes hr hq).mpr (by omega)
  have h1 : n ≡ n' [MOD r] := by rw [Nat.ModEq,hb,hf,Nat.add_mul_mod_self_left]
  have h2 : n ≡ n' [MOD q] := by rw [Nat.ModEq,ha,he,Nat.add_mul_mod_self_right]
  have h := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨h1,h2⟩
  rw [pow_succ] at hn hn'
  apply h.eq_of_abs_lt
  rw [abs_lt]
  constructor <;> omega

#print axioms seat_cap_47
#print axioms get_decomp
#print axioms common_factor_47
#print axioms cross_order
#print axioms cross_pin
end Josephus

open Finset
namespace Josephus

def MarkedBy (n k : ℕ) (U : Finset ℕ) (P Q : ℕ → ℕ) : Prop :=
  ∀ i ∈ U, Decomp n k i (P i) (Q i)

theorem choose_marks {n k : ℕ} {U : Finset ℕ} (hk : 47 ≤ k)
    (hn : 2^k ≤ n ∧ n < 2^(k+1))
    (hu : U ⊆ allowed n (k^3) (preCut k) \ chosen n (k^3)) :
    ∃ P Q, MarkedBy n k U P Q := by
  have hh : ∀ i, ∃ p q, i ∈ U → Decomp n k i p q := by
    intro i
    by_cases h : i ∈ U
    · obtain ⟨p,q,hpq⟩ := get_decomp hk hn (hu h)
      exact ⟨p,q,fun _ => hpq⟩
    · exact ⟨0,0,fun hi => False.elim (h hi)⟩
  choose P Q h using hh
  exact ⟨P,Q,h⟩

theorem primes_injective {n k : ℕ} {U : Finset ℕ} {P Q : ℕ → ℕ}
    (hk : 47 ≤ k) (hm : MarkedBy n k U P Q) :
    Set.InjOn P (↑U : Set ℕ) ∧ Set.InjOn Q (↑U : Set ℕ) := by
  constructor
  · intro i hi j hj he
    obtain ⟨ha,hp,_,hz,_,hi'⟩ := hm i hi
    obtain ⟨hb,_,_,_,_,hj'⟩ := hm j hj
    rw [← he] at hj'
    exact common_factor_47 (n := n) hk hp hz ha hb
      (by rw [hi',Nat.add_mul_mod_self_left]) (by rw [hj',Nat.add_mul_mod_self_left])
  · intro i hi j hj he
    obtain ⟨ha,_,hq,hz,hpq,hi'⟩ := hm i hi
    obtain ⟨hb,_,_,_,_,hj'⟩ := hm j hj
    rw [← he] at hj'
    exact common_factor_47 (n := n) hk hq (hz.trans_le hpq) ha hb
      (by rw [hi',Nat.add_mul_mod_self_right]) (by rw [hj',Nat.add_mul_mod_self_right])

/-- Each marked vertex except possibly one requires two different primes.
    An overlap between the two prime images can only be a square. -/
theorem prime_pool {n k : ℕ} {U : Finset ℕ} {P Q : ℕ → ℕ}
    (hk : 47 ≤ k) (hm : MarkedBy n k U P Q) :
    2*U.card ≤ (U.image P ∪ U.image Q).card + 1 := by
  obtain ⟨ha,hb⟩ := primes_injective hk hm
  have aux (p : ℕ) (hp : p ∈ U.image P ∩ U.image Q) :
      ∃ i ∈ U, P i = p ∧ Q i = p := by
    obtain ⟨h1,h2⟩ := mem_inter.mp hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h1
    obtain ⟨j,hj,he⟩ := mem_image.mp h2
    obtain ⟨hi',hp',_,hz,_,he1⟩ := hm i hi
    obtain ⟨hj',_,_,_,_,he2⟩ := hm j hj
    rw [he] at he2
    have h := common_factor_47 (n := n) hk hp' hz hi' hj'
      (by rw [he1,Nat.add_mul_mod_self_left]) (by rw [he2,Nat.add_mul_mod_self_right])
    subst j
    exact ⟨i,hi,rfl,he⟩
  have hcap : (U.image P ∩ U.image Q).card ≤ 1 := by
    apply card_le_one.mpr
    intro p hp q hq
    obtain ⟨i,hi,hi',hi''⟩ := aux p hp
    obtain ⟨j,hj,hj',hj''⟩ := aux q hq
    rcases lt_trichotomy (P i) (P j) with h|h|h
    · have := (cross_order hk (hm i hi) (hm j hj) h).2
      omega
    · omega
    · have := (cross_order hk (hm j hj) (hm i hi) h).2
      omega
  have hh := card_union_add_card_inter (U.image P) (U.image Q)
  rw [Finset.card_image_of_injOn ha,Finset.card_image_of_injOn hb] at hh
  omega

theorem star_certificate {n k : ℕ} {F : Finset ℕ}
    (hk : 47 ≤ k) (hn : 2^k ≤ n ∧ n < 2^(k+1))
    (hf : F ⊆ induced (k^3) (allowed n (k^3) (preCut k))) (hm : ∀ v ∈ support (k^3) F \ chosen n (k^3), degree (k^3) F v ≤ 1) :
    let U := support (k^3) F \ chosen n (k^3)
    let d := (F ∩ induced (k^3) U).card
    let w := (F ∩ wins n (k^3)).card
    ∃ P Q, MarkedBy n k U P Q ∧
      F.card + d = w + (U.image P).card ∧
      2*(F.card + d) ≤ 2*w + (U.image P ∪ U.image Q).card + 1 ∧
      ∀ i ∈ U, ∀ j ∈ U, P i < P j →
        ∀ t, 2^k ≤ t ∧ t < 2^(k+1) →
          t % Q i = label i % Q i → t % P j = label j % P j → t = n := by
  intro U d w
  have hu : U ⊆ allowed n (k^3) (preCut k) \ chosen n (k^3) :=
    sdiff_subset_sdiff (support_in hf) Subset.rfl
  obtain ⟨P,Q,h⟩ := choose_marks hk hn hu
  have he : F.card + d = w + U.card := by
    unfold w
    have h2 : 2 ≤ k^3 := by have := Nat.pow_le_pow_left hk 3; omega
    rw [wins_induced n h2]
    exact leaf_rebate _ (hf.trans (filter_subset _ _)) hm
  have hcard := Finset.card_image_of_injOn (primes_injective hk h).1
  have hp := prime_pool hk h
  refine ⟨P,Q,h,by omega,by omega,?_⟩
  intro i hi j hj hlt t ht h1 h2
  exact (cross_pin hk hn ht (h i hi) (h j hj) hlt h1 h2).symm

theorem matching_certificate {n k : ℕ} {F : Finset ℕ}
    (hk : 47 ≤ k) (hn : 2^k ≤ n ∧ n < 2^(k+1))
    (hf : F ⊆ induced (k^3) (allowed n (k^3) (preCut k))) (hm : IsMatching (k^3) F) :
    let U := support (k^3) F \ chosen n (k^3)
    let d := (F ∩ induced (k^3) U).card
    let w := (F ∩ wins n (k^3)).card
    ∃ P Q, MarkedBy n k U P Q ∧
      F.card + d = w + (U.image P).card ∧
      2*(F.card + d) ≤ 2*w + (U.image P ∪ U.image Q).card + 1 ∧
      ∀ i ∈ U, ∀ j ∈ U, P i < P j →
        ∀ t, 2^k ≤ t ∧ t < 2^(k+1) →
          t % Q i = label i % Q i → t % P j = label j % P j → t = n := by
  exact star_certificate hk hn hf (fun v _ => hm v)

#print axioms star_certificate
#print axioms choose_marks
#print axioms primes_injective
#print axioms prime_pool
#print axioms matching_certificate
end Josephus

open Finset
namespace Josephus

/-- Only test vertices incident to at least two steps. Keep every step whose
    tested endpoints are good. Unqueried vertices have original degree one. -/
def keep (m : ℕ) (F A : Finset ℕ) := F.filter fun c =>
  (degree m F (pos c 0 m) ≤ 1 ∨ pos c 0 m ∈ A) ∧
  (degree m F (pos c 1 m) ≤ 1 ∨ pos c 1 m ∈ A)

def isolatedEdges (m : ℕ) (F : Finset ℕ) := F.filter fun c =>
  degree m F (pos c 0 m) ≤ 1 ∧ degree m F (pos c 1 m) ≤ 1

theorem keep_good (m : ℕ) (F A : Finset ℕ) :
    keep m F A ∩ induced m A = F ∩ induced m A := by
  ext c
  simp only [keep,induced,mem_inter,mem_filter]
  grind

theorem keep_leaf (m : ℕ) (F A : Finset ℕ) :
    ∀ v ∈ support m (keep m F A) \ A, degree m (keep m F A) v ≤ 1 := by
  intro v hv
  have hs : keep m F A ⊆ F := filter_subset _ _
  have ht : degree m (keep m F A) v ≤ degree m F v :=
    Nat.add_le_add (card_le_card (filter_subset_filter _ hs)) (card_le_card (filter_subset_filter _ hs))
  apply ht.trans
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hv
  rcases mem_union.mp ha with h|h
  · obtain ⟨c,hc,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp hc).2.1.resolve_right hb
  · obtain ⟨c,hc,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp hc).2.2.resolve_right hb

theorem keep_doubles (m : ℕ) (F A : Finset ℕ) :
    keep m F A ∩ induced m (support m (keep m F A) \ A) =
    isolatedEdges m F ∩ induced m (support m F \ A) := by
  ext c
  have hs (G : Finset ℕ) (hc : c ∈ G) : pos c 0 m ∈ support m G ∧ pos c 1 m ∈ support m G :=
    ⟨mem_union_left _ (mem_image.mpr ⟨c,hc,rfl⟩),mem_union_right _ (mem_image.mpr ⟨c,hc,rfl⟩)⟩
  simp only [mem_inter,induced,mem_filter,mem_sdiff]
  constructor
  · rintro ⟨hc,h1,⟨_,h2⟩,_,h3⟩
    obtain ⟨ha,hb,hd⟩ := mem_filter.mp hc
    exact ⟨mem_filter.mpr ⟨ha,hb.resolve_right h2,hd.resolve_right h3⟩,h1,
      ⟨(hs F ha).1,h2⟩,(hs F ha).2,h3⟩
  · rintro ⟨hc,h1,⟨_,h2⟩,_,h3⟩
    obtain ⟨ha,hb,hd⟩ := mem_filter.mp hc
    have hh : c ∈ keep m F A := mem_filter.mpr ⟨ha,Or.inl hb,Or.inl hd⟩
    exact ⟨hh,h1,⟨(hs _ hh).1,h2⟩,(hs _ hh).2,h3⟩

theorem keep_exact {m : ℕ} {F : Finset ℕ} (A : Finset ℕ) (hf : F ⊆ Icc 1 m) :
    (keep m F A).card + (isolatedEdges m F ∩ induced m (support m F \ A)).card =
    (F ∩ induced m A).card + (support m (keep m F A) \ A).card := by
  have hs : keep m F A ⊆ F := filter_subset _ _
  have h := leaf_rebate A (hs.trans hf) (keep_leaf m F A)
  dsimp only at h
  rwa [keep_good,keep_doubles] at h

theorem keep_certificate {n k : ℕ} {F : Finset ℕ}
    (hk : 47 ≤ k) (hn : 2^k ≤ n ∧ n < 2^(k+1))
    (hf : F ⊆ induced (k^3) (allowed n (k^3) (preCut k))) :
    let A := chosen n (k^3)
    let G := keep (k^3) F A
    let U := support (k^3) G \ A
    let d := (isolatedEdges (k^3) F ∩ induced (k^3) (support (k^3) F \ A)).card
    let w := (F ∩ wins n (k^3)).card
    ∃ P Q, MarkedBy n k U P Q ∧
      G.card + d = w + (U.image P).card ∧
      2*(G.card + d) ≤ 2*w + (U.image P ∪ U.image Q).card + 1 ∧
      ∀ i ∈ U, ∀ j ∈ U, P i < P j →
        ∀ t, 2^k ≤ t ∧ t < 2^(k+1) →
          t % Q i = label i % Q i → t % P j = label j % P j → t = n := by
  have h2 : 2 ≤ k^3 := by have := Nat.pow_le_pow_left hk 3; omega
  have hs : keep (k^3) F (chosen n (k^3)) ⊆ F := filter_subset _ _
  have h := star_certificate hk hn (hs.trans hf) (keep_leaf _ _ _)
  dsimp only at h ⊢
  rw [wins_induced n h2,keep_good,keep_doubles] at h
  rwa [wins_induced n h2]

#print axioms keep_leaf
#print axioms keep_doubles
#print axioms keep_exact
#print axioms keep_certificate
end Josephus

open Finset
namespace Josephus

def crossTable (U : Finset ℕ) (P Q : ℕ → ℕ) :=
  (U.offDiag.filter fun a => P a.1 < P a.2).image
    (fun a => (a, Q a.1, P a.2))

theorem crossTable_size {U : Finset ℕ} {P Q : ℕ → ℕ} (hp : Set.InjOn P (↑U : Set ℕ)) :
    2*(crossTable U P Q).card = U.card*(U.card-1) := by
  let L := U.offDiag.filter fun a => P a.1 < P a.2
  let R := U.offDiag.filter fun a => ¬P a.1 < P a.2
  have he : L.image Prod.swap = R := by
    ext a
    obtain ⟨i,j⟩ := a
    constructor
    · intro h
      obtain ⟨⟨x,y⟩,hm,he⟩ := mem_image.mp h
      obtain ⟨hi,hj⟩ := Prod.mk.inj he
      subst i
      subst j
      obtain ⟨ha,hb⟩ := mem_filter.mp hm
      obtain ⟨hx,hy,hxy⟩ := mem_offDiag.mp ha
      exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hy,hx,hxy.symm⟩,not_lt.mpr hb.le⟩
    · intro h
      obtain ⟨ha,hb⟩ := mem_filter.mp h
      obtain ⟨hi,hj,hij⟩ := mem_offDiag.mp ha
      have hne : P i ≠ P j := fun h => hij (hp hi hj h)
      exact mem_image.mpr ⟨(j,i),mem_filter.mpr
        ⟨mem_offDiag.mpr ⟨hj,hi,hij.symm⟩,lt_of_le_of_ne (not_lt.mp hb) hne.symm⟩,rfl⟩
  have h1 : L.card = R.card := by
    rw [← he,Finset.card_image_of_injective _ Prod.swap_injective]
  have h2 : L.card + R.card = U.offDiag.card := card_filter_add_card_filter_not _
  rw [offDiag_card] at h2
  have h3 : (crossTable U P Q).card = L.card :=
    Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)
  rw [Nat.mul_sub, mul_one]
  omega

theorem crossTable_disjoint {n n' k : ℕ} {U V : Finset ℕ} {P Q R S : ℕ → ℕ}
    (hk : 47 ≤ k) (hn : 2^k ≤ n ∧ n < 2^(k+1)) (hn' : 2^k ≤ n' ∧ n' < 2^(k+1))
    (hne : n ≠ n') (hu : MarkedBy n k U P Q) (hv : MarkedBy n' k V R S) :
    Disjoint (crossTable U P Q) (crossTable V R S) := by
  apply disjoint_left.mpr
  intro t ht ht'
  obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
  obtain ⟨b,hb,he⟩ := mem_image.mp ht'
  obtain ⟨hba,he'⟩ := Prod.mk.inj he
  subst b
  obtain ⟨hQ,hP⟩ := Prod.mk.inj he'
  obtain ⟨ha,hlt⟩ := mem_filter.mp ha
  obtain ⟨hi,hj,_⟩ := mem_offDiag.mp ha
  obtain ⟨hi',hj',_⟩ := mem_offDiag.mp (mem_filter.mp hb).1
  have ha' := (hv _ hi').2.2.2.2.2
  have hb' := (hv _ hj').2.2.2.2.2
  exact hne (cross_pin hk hn hn' (hu _ hi) (hu _ hj) hlt
    (by rw [← hQ,ha',Nat.add_mul_mod_self_right])
    (by rw [← hP,hb',Nat.add_mul_mod_self_left]))

theorem crossTable_total {k : ℕ} (hk : 47 ≤ k) (X : Finset ℕ)
    (U : ℕ → Finset ℕ) (P Q : ℕ → ℕ → ℕ)
    (hn : ∀ n ∈ X, 2^k ≤ n ∧ n < 2^(k+1))
    (hm : ∀ n ∈ X, MarkedBy n k (U n) (P n) (Q n)) :
    2*(X.biUnion fun n => crossTable (U n) (P n) (Q n)).card =
      ∑ n ∈ X, (U n).card*((U n).card-1) := by
  have hd : (↑X : Set ℕ).PairwiseDisjoint (fun n => crossTable (U n) (P n) (Q n)) :=
    fun i hi j hj hne => crossTable_disjoint hk (hn i hi) (hn j hj) hne (hm i hi) (hm j hj)
  rw [card_biUnion hd,mul_sum]
  exact sum_congr rfl (fun n h => crossTable_size (primes_injective hk (hm n h)).1)

#print axioms crossTable_size
#print axioms crossTable_disjoint
#print axioms crossTable_total
end Josephus

open Finset
namespace Josephus

/-- A failure requires a whole table of pairs at the same input, even if
    the pre-sieve graph has parallel edges and many high-degree vertices. -/
theorem failure_table {n k : ℕ} {F : Finset ℕ}
    (hk : 47 ≤ k) (hn : 2^k ≤ n ∧ n < 2^(k+1))
    (hf : F ⊆ induced (k^3) (allowed n (k^3) (preCut k)))
    (hfail : (wins n (k^3)).card < k/3) :
    let A := chosen n (k^3)
    let G := keep (k^3) F A
    let U := support (k^3) G \ A
    let d := (isolatedEdges (k^3) F ∩ induced (k^3) (support (k^3) F \ A)).card
    let b := G.card + d + 1 - k/3
    ∃ P Q, MarkedBy n k U P Q ∧
      b ≤ (U.image P).card ∧ 2*b ≤ (U.image P ∪ U.image Q).card + 1 ∧
      b*(b-1) ≤ 2*(crossTable U P Q).card := by
  intro A G U d b
  obtain ⟨P,Q,hm,h1,h2,_⟩ := keep_certificate hk hn hf
  have hw : (F ∩ wins n (k^3)).card < k/3 :=
    lt_of_le_of_lt (card_le_card inter_subset_right) hfail
  have hb : b ≤ (U.image P).card := by
    change G.card + d = (F ∩ wins n (k^3)).card + (U.image P).card at h1
    unfold b
    omega
  have ht := (primes_injective hk hm).1
  have hdu : b ≤ U.card := hb.trans card_image_le
  exact ⟨P,Q,hm,hb,(Nat.mul_le_mul_left 2 hdu).trans (prime_pool hk hm),
    (Nat.mul_le_mul hdu (Nat.sub_le_sub_right hdu 1)).trans_eq
      (crossTable_size (Q := Q) ht).symm⟩

/-- Rational part of the five-instance obstruction. The individual counts
    are numerical inputs, not kernel evaluations of the Josephus recurrence. -/
theorem five_pair_cost :
    1 < (8515 : ℚ)/40470 + 215496/1762503 + 9591/30876 + 5995/27966 + 12561/57970 := by
  norm_num

#print axioms failure_table
#print axioms five_pair_cost
end Josephus
end

section
open Finset
namespace Josephus

/-- Two jumps in the ordered list need not be adjacent. Their horizontal
    widths are b,d and their positive vertical drops a,c. The intervening
    gaps are u and t. The four labels lie in a common short interval. -/
theorem separated_slope {n p q a b c d t u X Y Z W L R : ℕ}
    (hx : n = X+p*(q+c+t+a)) (hy : n = Y+(p+b)*(q+c+t))
    (hw : n = W+(p+b+u)*(q+c)) (hz : n = Z+(p+b+u+d)*q)
    (hX : X ≤ L+R) (hY : L ≤ Y) (hW : L ≤ W) (hZ : Z ≤ L+R)
    (hb : 0 < b) (hgap : R < a*d) : b*c < a*d := by
  by_contra! h
  have h1 := congrArg (fun x : ℕ => d*x) (hx.symm.trans hy)
  have h2 := congrArg (fun x : ℕ => b*x) (hw.symm.trans hz)
  have e : p*(a*d) + d*X + b*Z =
      p*(b*c) + (b+d)*(b*c) + b*d*t + b*c*u + d*Y + b*W := by
    nlinarith
  -- label signs are fixed by the order of the factor pairs
  have hh := Nat.mul_le_mul_left p h
  have hh' := Nat.mul_le_mul_left (b+d) h
  have hl := Nat.mul_lt_mul_of_pos_left hgap (show 0 < b+d by omega)
  have h3 := Nat.mul_le_mul_left d hX
  have h4 := Nat.mul_le_mul_left b hZ
  have h5 := Nat.mul_le_mul_left d hY
  have h6 := Nat.mul_le_mul_left b hW
  linarith only [e,hh,hh',hl,h3,h4,h5,h6,Nat.zero_le (b*d*t),Nat.zero_le (b*c*u)]

/-- Steep slabs force all drops large enough for the preceding lemma.
    Horizontal gaps are at least two, since the factors are odd. -/
theorem steep_drop {n p q a b X Y L R P Q : ℕ}
    (hx : n = X+p*(q+a)) (hy : n = Y+(p+b)*q)
    (hX : X ≤ L+R) (hY : L ≤ Y) (hb : 2 ≤ b)
    (hp : p ≤ P) (hq : Q ≤ q) (hs : P*R + 2*R < 4*Q) : R < a*2 := by
  by_contra! h
  have h1 := Nat.mul_le_mul hp h
  have h2 := Nat.mul_le_mul hb hq
  nlinarith

/-- Count any family of jumps with different vectors. Split at two
    independently chosen thresholds in factor and cofactor coordinates. -/
theorem jump_budget (J : Finset ℕ) (a b : ℕ → ℕ) (u v : ℕ)
    (hu : 0 < u) (hv : 0 < v)
    (hi : Set.InjOn (fun i => (a i,b i)) (↑J : Set ℕ)) :
    J.card ≤ u*v + (∑ i ∈ J, a i)/u + (∑ i ∈ J, b i)/v := by
  let S := J.filter fun i => a i < u ∧ b i < v
  let A := J.filter fun i => u ≤ a i
  let B := J.filter fun i => v ≤ b i
  have hS : S.card ≤ u*v := by
    let f := fun i => (a i,b i)
    have hh : Set.InjOn f (↑S : Set ℕ) := hi.mono (show (↑S : Set ℕ) ⊆ ↑J from filter_subset _ _)
    have hs : S.image f ⊆ range u ×ˢ range v := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      obtain ⟨ha,hb⟩ := (mem_filter.mp hi).2
      exact mem_product.mpr ⟨mem_range.mpr ha,mem_range.mpr hb⟩
    have h := card_le_card hs
    rwa [card_image_of_injOn hh,card_product,card_range,card_range] at h
  have cut (f : ℕ → ℕ) (t : ℕ) (ht : 0 < t) :
      (J.filter fun i => t ≤ f i).card ≤ (∑ i ∈ J, f i)/t := by
    apply (Nat.le_div_iff_mul_le ht).mpr
    calc
      _ = ∑ _i ∈ J.filter (fun i => t ≤ f i), t := by simp
      _ ≤ ∑ i ∈ J.filter (fun i => t ≤ f i), f i :=
        sum_le_sum fun _ h => (mem_filter.mp h).2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
  have hs : J ⊆ S ∪ A ∪ B := by
    intro i hi
    simp only [S,A,B,mem_union,mem_filter,hi,true_and]
    omega
  have := card_le_card hs
  have := card_union_le (S ∪ A) B
  have := card_union_le S A
  have hA : A.card ≤ (∑ i ∈ J, a i)/u := cut _ _ hu
  have hB : B.card ≤ (∑ i ∈ J, b i)/v := cut _ _ hv
  omega

#print axioms steep_drop
#print axioms jump_budget
#print axioms separated_slope
end Josephus
end

section
open Finset
namespace Josephus

/-- Orient the edges being used from an older endpoint to a fresh child.
    The component labels need only be constant on the edges. -/
structure RootedSteps (m : ℕ) (F : Finset ℕ) (parent child depth block : ℕ → ℕ) : Prop where
  ends : ∀ c ∈ F, (pos c 0 m = parent c ∧ pos c 1 m = child c) ∨
    (pos c 1 m = parent c ∧ pos c 0 m = child c)
  fresh : Set.InjOn child (↑F : Set ℕ)
  older : ∀ c ∈ F, depth (parent c) < depth (child c)
  same : ∀ c ∈ F, block (parent c) = block (child c)

theorem forest_cost {m : ℕ} {F S : Finset ℕ} {parent child depth block : ℕ → ℕ}
    (hr : RootedSteps m F parent child depth block) (hs : S ⊆ F) :
    S.card + (S.image (block ∘ child)).card ≤ (support m S).card := by
  let V := support m S
  let C := S.image child
  have ends (c : ℕ) (hc : c ∈ S) : parent c ∈ V ∧ child c ∈ V := by
    have ha : pos c 0 m ∈ V := mem_union_left _ (mem_image.mpr ⟨c,hc,rfl⟩)
    have hb : pos c 1 m ∈ V := mem_union_right _ (mem_image.mpr ⟨c,hc,rfl⟩)
    rcases hr.ends c (hs hc) with h|h
    · rw [← h.1,← h.2]; exact ⟨ha,hb⟩
    · rw [← h.1,← h.2]; exact ⟨hb,ha⟩
  have hC : C ⊆ V := by
    intro x hx
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hx
    exact (ends c hc).2
  have hB : S.image (block ∘ child) ⊆ (V \ C).image block := by
    intro i hi
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hi
    let T := V.filter fun x => block x = block (child c)
    have hT : T.Nonempty := ⟨child c,mem_filter.mpr ⟨(ends c hc).2,rfl⟩⟩
    obtain ⟨x,hx,hmin⟩ := exists_min_image T depth hT
    obtain ⟨hx,hb⟩ := mem_filter.mp hx
    refine mem_image.mpr ⟨x,mem_sdiff.mpr ⟨hx,?_⟩,hb⟩
    intro hmem
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hmem
    have ht : parent j ∈ T := mem_filter.mpr
      ⟨(ends j hj).1,(hr.same j (hs hj)).trans hb⟩
    exact (hr.older j (hs hj)).not_ge (hmin _ ht)
  have hb : (S.image (block ∘ child)).card ≤ (V \ C).card := (card_le_card hB).trans card_image_le
  have hi : Set.InjOn child (↑S : Set ℕ) := hr.fresh.mono hs
  have he : C.card = S.card := card_image_of_injOn hi
  have ht := card_sdiff_add_card_eq_card hC
  change _ ≤ V.card
  omega

/-- The total number of steps above a trial capacity u in each block is
    a dual witness for the cost of any subset S of successful steps. -/
theorem forest_dual {m : ℕ} {F S : Finset ℕ} {parent child depth block : ℕ → ℕ}
    (hr : RootedSteps m F parent child depth block) (hs : S ⊆ F) (u : ℕ) :
    let f := block ∘ child
    S.card ≤ ((support m S).card - S.card)*u +
      ∑ i ∈ F.image f, ((F.filter fun c => f c = i).card - u) := by
  intro f
  have hl : (S.image f).card ≤ (support m S).card - S.card := by
    have hh := forest_cost hr hs
    change S.card + (S.image f).card ≤ _ at hh
    omega
  have he : ∑ i ∈ S.image f, (S.filter fun c => f c = i).card = S.card := by
    rw [sum_card_fiberwise_eq_card_filter S (S.image f) f,
      filter_true_of_mem (fun i hi => mem_image.mpr ⟨i,hi,rfl⟩)]
  calc
    _ = _ := he.symm
    _ ≤ ∑ i ∈ S.image f, (u + ((F.filter fun c => f c = i).card - u)) := by
      apply sum_le_sum
      intro i _
      have h := card_le_card (filter_subset_filter (fun c => f c = i) hs)
      omega
    _ = (S.image f).card*u + ∑ i ∈ S.image f, ((F.filter fun c => f c = i).card - u) :=
      by simp [sum_add_distrib]
    _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_right _ hl)
      (sum_le_sum_of_subset_of_nonneg (image_mono _ hs) (fun _ _ _ => Nat.zero_le _))

/-- A selected set of steps may share any endpoints, including both.
    The number of positive seat checks is bounded by the roots plus the steps. -/
theorem positive_steps {m n : ℕ} (hm : 2 ≤ m) {S R : Finset ℕ} {child : ℕ → ℕ}
    (hs : S ⊆ Icc 1 m) (hcover : support m S ⊆ R ∪ S.image child)
    (hp : R ∪ S.image child ⊆ chosen n m) :
    S.card ≤ (wins n m).card ∧ (support m S).card ≤ R.card + S.card := by
  constructor
  · rw [wins_induced n hm]
    apply card_le_card
    intro c hc
    exact mem_filter.mpr ⟨hs hc,
      hp (hcover (mem_union_left _ (mem_image.mpr ⟨c,hc,rfl⟩))),
      hp (hcover (mem_union_right _ (mem_image.mpr ⟨c,hc,rfl⟩)))⟩
  · exact (card_le_card hcover).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left card_image_le _))

#print axioms forest_cost
#print axioms forest_dual
#print axioms positive_steps
end Josephus
end

section
open Finset
namespace Josephus

theorem large_prime_run {x d l : ℕ} (hl : l.Prime)
    (hp : ∀ i < l, l < x+d*i ∧ (x+d*i).Prime) : l ∣ d := by
  by_contra h
  have hc := hl.coprime_iff_not_dvd.mpr h
  let f := fun i => (x+d*i)%l
  have hi : Set.InjOn f (↑(range l) : Set ℕ) := by
    intro i hi j hj he
    have ht : x+d*i ≡ x+d*j [MOD l] := he
    exact (Nat.ModEq.cancel_left_of_coprime hc (ht.add_left_cancel' x)).eq_of_lt_of_lt
      (mem_range.mp hi) (mem_range.mp hj)
  have hs : (range l).image f ⊆ (range l).erase 0 := by
    intro y hy
    obtain ⟨i,hi',rfl⟩ := mem_image.mp hy
    obtain ⟨h1,h2⟩ := hp i (mem_range.mp hi')
    apply mem_erase.mpr
    refine ⟨fun he => ?_,mem_range.mpr (Nat.mod_lt _ hl.pos)⟩
    have hh := (Nat.dvd_prime h2).mp (Nat.dvd_of_mod_eq_zero (show (x+d*i)%l=0 from he))
    have := hl.two_le
    omega
  have hh := card_le_card hs
  rw [Finset.card_image_of_injOn hi,card_erase_of_mem (mem_range.mpr hl.pos),card_range] at hh
  have := hl.two_le
  omega

theorem progression_area {n p q a b j h X Y Z L R : ℕ}
    (hx : n = X+p*(q+a*(j+h))) (hy : n = Y+(p+b*j)*(q+a*h))
    (hz : n = Z+(p+b*(j+h))*q) (hX : X ≤ L+R) (hY : L ≤ Y) (hZ : Z ≤ L+R)
    (hb : 0 < b) (hj : 0 < j) : j*h*(a*b) ≤ R := by
  by_contra! ht
  have e1 : n = X+p*(q+a*h+0+a*j) := by rw [hx]; ring
  have e2 : n = Y+(p+b*j)*(q+a*h+0) := by simpa using hy
  have e3 : n = Y+(p+b*j+0)*(q+a*h) := by simpa using hy
  have e4 : n = Z+(p+b*j+0+b*h)*q := by rw [hz]; ring
  have hh : R < (a*j)*(b*h) := by convert ht using 1; ring
  have he := separated_slope e1 e2 e3 e4 hX hY hY hZ (Nat.mul_pos hb hj) hh
  exact he.ne (by ring)

theorem eleven_stride {x d : ℕ} (hd : 0 < d)
    (hp : ∀ i < 11, 11 < x+d*i ∧ (x+d*i).Prime) : 2310 ≤ d := by
  have hh (l : ℕ) (hl : l.Prime) (hle : l ≤ 11) : l ∣ d :=
    large_prime_run (x := x) hl fun i hi => by
      obtain ⟨h1,h2⟩ := hp i (by omega)
      exact ⟨by omega,h2⟩
  have h2 := hh 2 Nat.prime_two (by decide)
  have h3 := hh 3 Nat.prime_three (by decide)
  have h5 := hh 5 (by decide) (by decide)
  have h7 := hh 7 (by decide) (by decide)
  have h11 := hh 11 (by decide) (by decide)
  have h6 : 6 ∣ d := (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd h2 h3
  have h30 : 30 ∣ d := (by decide : Nat.Coprime 6 5).mul_dvd_of_dvd_of_dvd h6 h5
  have h210 : 210 ∣ d := (by decide : Nat.Coprime 30 7).mul_dvd_of_dvd_of_dvd h30 h7
  exact Nat.le_of_dvd hd ((by decide : Nat.Coprime 210 11).mul_dvd_of_dvd_of_dvd h210 h11)

/-- Both progressions are listed in increasing order, so the cofactor
    progression runs backwards relative to the small factors. -/
theorem no_eleven {n p q a b L R : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hp : ∀ i < 11, 11 < p+b*i ∧ (p+b*i).Prime)
    (hq : ∀ i < 11, 11 < q+a*i ∧ (q+a*i).Prime)
    (hs : R < 25*2310^2)
    (hy : ∀ i < 11, ∃ x, L ≤ x ∧ x ≤ L+R ∧ n=x+(p+b*i)*(q+a*(10-i))) : False := by
  obtain ⟨x,_,hx,hx'⟩ := hy 0 (by decide)
  obtain ⟨y,hly,_,hy'⟩ := hy 5 (by decide)
  obtain ⟨z,_,hz,hz'⟩ := hy 10 (by decide)
  have e1 : n=x+p*(q+a*(5+5)) := by simpa using hx'
  have e2 : n=y+(p+b*5)*(q+a*5) := hy'
  have e3 : n=z+(p+b*(5+5))*q := by simpa using hz'
  have hh := progression_area e1 e2 e3 hx hly hz hb (by decide)
  have hg := Nat.mul_le_mul (eleven_stride ha hq) (eleven_stride hb hp)
  omega

#print axioms large_prime_run
#print axioms progression_area
#print axioms no_eleven
end Josephus
end

section
open Finset
namespace Josephus

/-- The parallel refutation desk observed the extra factor 3. -/
theorem residue_three {n x p q : ℕ} (hn : n%3 ≠ 0) (hx : x%3 ≠ 0)
    (hp : p%3 ≠ 0) (hq : q%3 ≠ 0) (he : n=x+p*q) :
    (p*n+q)%3=0 := by
  have test : ∀ a b c : Fin 3, a.val ≠ 0 → b.val ≠ 0 → c.val ≠ 0 →
      (a.val+b.val*c.val)%3 ≠ 0 → (b.val*((a.val+b.val*c.val)%3)+c.val)%3=0 := by decide
  have eh : n%3 = (x%3+p%3*(q%3))%3 := by simp [he,Nat.add_mod,Nat.mul_mod]
  rw [eh] at hn
  have ht := test ⟨x%3,by omega⟩ ⟨p%3,by omega⟩ ⟨q%3,by omega⟩ hx hp hq hn
  rw [Nat.add_mod,Nat.mul_mod,eh]
  simpa only [Nat.mod_add_mod] using ht

theorem jump_mod_three {p q n a b : ℕ}
    (h1 : (p*n+(q+a))%3=0) (h2 : ((p+b)*n+q)%3=0) : a ≡ b*n [MOD 3] := by
  have hh : (p*n+q)+a ≡ (p*n+q)+b*n [MOD 3] := by
    rw [Nat.ModEq,show p*n+q+a = p*n+(q+a) by ring,
      show p*n+q+b*n = (p+b)*n+q by ring,h1,h2]
  exact hh.add_left_cancel' _

theorem twelve_gap {n p q a b c d : ℕ}
    (h1 : (p*n+(q+c+a))%3=0) (h2 : ((p+b)*n+(q+c))%3=0)
    (h3 : ((p+b+d)*n+q)%3=0)
    (ha : 2 ∣ a) (hb : 2 ∣ b) (hc : 2 ∣ c) (hd : 2 ∣ d) (hlt : a*d < b*c) :
    a*d + 12 ≤ b*c := by
  have hm3 : a*d ≡ b*c [MOD 3] := by
    have hx := (jump_mod_three h1 h2).mul_right d
    have hy := (jump_mod_three h2 h3).mul_left b
    rw [show b*n*d = b*(d*n) by ring] at hx
    exact hx.trans hy.symm
  have hm4 : a*d ≡ b*c [MOD 4] :=
    (Nat.mod_eq_zero_of_dvd (show 4 ∣ a*d from Nat.mul_dvd_mul ha hd)).trans
      (Nat.mod_eq_zero_of_dvd (show 4 ∣ b*c from Nat.mul_dvd_mul hb hc)).symm
  have hm : a*d ≡ b*c [MOD 12] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 3 4)).mp ⟨hm3,hm4⟩
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) ((Nat.modEq_iff_dvd' hlt.le).mp hm)
  omega

theorem reverse_cost {n X Y Z p q a b c d s : ℕ}
    (hx : n = X+p*(q+c+a)) (hy : n = Y+(p+b)*(q+c)) (hz : n = Z+(p+b+d)*q)
    (hs : a*d+s ≤ b*c) :
    p*s+(b+d)*(b*c)+(b+d)*Y ≤ d*X+b*Z := by
  have he := defect_identity hx hy hz
  have hh := Nat.mul_le_mul_left p hs
  linarith only [he,hh]

theorem reverse_twelve {n X Y Z p q a b c d : ℕ}
    (hx : n = X+p*(q+c+a)) (hy : n = Y+(p+b)*(q+c)) (hz : n = Z+(p+b+d)*q)
    (hn : n%3 ≠ 0) (hX : X%3 ≠ 0) (hY : Y%3 ≠ 0) (hZ : Z%3 ≠ 0)
    (hp : p%3 ≠ 0) (hr : (p+b)%3 ≠ 0) (ht : (p+b+d)%3 ≠ 0)
    (hu : (q+c+a)%3 ≠ 0) (hv : (q+c)%3 ≠ 0) (hw : q%3 ≠ 0)
    (ha : 2 ∣ a) (hb : 2 ∣ b) (hc : 2 ∣ c) (hd : 2 ∣ d) (hlt : a*d < b*c) :
    p*12+(b+d)*(b*c)+(b+d)*Y ≤ d*X+b*Z :=
  reverse_cost hx hy hz (twelve_gap (residue_three hn hX hp hu hx)
    (residue_three hn hY hr hv hy) (residue_three hn hZ ht hw hz) ha hb hc hd hlt)

#print axioms residue_three
#print axioms twelve_gap
#print axioms reverse_twelve
end Josephus
end

section
open Finset
namespace Josephus

set_option maxHeartbeats 2000000 in
theorem curvature_scale {k : ℕ} (hk : 112 ≤ k) :
    (bound k+1)^2 < 32*preCut k := by
  by_cases hh : 160 ≤ k
  · have h1 : k^20 ≤ (2:ℕ)^k := by
      induction k, hh using Nat.le_induction with
      | base => norm_num
      | succ k h ih =>
        have hu : (k+1)^20 ≤ 2*k^20 := by
          obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le h
          rw [hd]
          ring_nf
          omega
        have h2 := ih (by omega)
        rw [pow_succ (2:ℕ) k]
        omega
    have h2 : k^8 ≤ preCut k := by
      by_contra! h
      have hs := Nat.pow_lt_pow_left h (by decide : 5 ≠ 0)
      have ht := Nat.pow_le_pow_left h1 2
      unfold preCut at hs
      rw [← pow_mul,← pow_mul] at hs ht
      have he : (2:ℕ)^(k*2) ≤ 2^((2*(k+1)+4)/5*5) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      exact hs.not_ge (ht.trans he)
    have hl := (limit k (by omega)).2.1
    have hh' := Nat.pow_le_pow_left (show bound k+1 ≤ k^4 by omega) 2
    rw [← pow_mul] at hh'
    change (bound k+1)^2 ≤ k^8 at hh'
    have h0 : 0 < k := by omega
    have hpos : 0 < k^8 := by positivity
    omega
  interval_cases k <;> decide

/-- A reverse turn at p, in units with determinant at least s, has
    8 s p bounded by the square of the label span plus four. -/
theorem reverse_square {p b c d R s : ℕ} (hb : 2 ≤ b) (hd : 2 ≤ d)
    (hbc : b*d ≤ b*c)
    (hcost : p*s+(b+d)*(b*c) ≤ (b+d)*R) :
    8*s*p ≤ (R+4)^2 := by
  have h1 : 2*(b+d) ≤ b*c+4 := by
    obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le hb
    obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le hd
    nlinarith [Nat.zero_le (x*y),congrArg (fun w => w*d) hx,congrArg (fun w => (2+x)*w) hy]
  have h2 : b*c ≤ R := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < b+d)
    omega
  have h3 : 2*(b+d)*R + (b*c+4)*(b*c) ≤ (b*c+4)*R + 2*(b+d)*(b*c) := by
    obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le h2
    rw [hx]
    linarith only [Nat.mul_le_mul_right x h1]
  have h4 : 4*((b*c+4)*R) ≤ (R+4)^2 + 4*((b*c+4)*(b*c)) := by
    rcases le_total R (4+2*(b*c)) with h|h
    · obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le h
      linarith only [congrArg (fun t => t^2) hx,congrArg (fun t => 2*R*t) hx,Nat.zero_le (x^2)]
    · obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le h
      rw [hx]
      linarith only [Nat.zero_le (x^2)]
  linarith only [hcost,h3,h4]

theorem no_reverse {n X Y Z p q a b c d R : ℕ}
    (hx : n = X+p*(q+c+a)) (hy : n = Y+(p+b)*(q+c)) (hz : n = Z+(p+b+d)*q)
    (hX : X ≤ 3+R) (hY : 3 ≤ Y) (hZ : Z ≤ 3+R)
    (ho : p ≤ q) (hr : R < 2*p) (hscale : (R+4)^2 < 32*p)
    (hb : 2 ≤ b) (hd : 2 ≤ d) (ha' : 2 ∣ a) (hb' : 2 ∣ b)
    (hc' : 2 ∣ c) (hd' : 2 ∣ d) : b*c ≤ a*d := by
  by_contra! h
  have hba : b ≤ a := by
    by_contra! hlt
    have h1 := Nat.mul_le_mul_left p (show a+2 ≤ b by omega)
    have h2 := Nat.mul_le_mul_left b (by omega : p ≤ q+c)
    nlinarith
  have h4 : a*d+4 ≤ b*c := by
    have : 4 ∣ a*d := Nat.mul_dvd_mul ha' hd'
    have : 4 ∣ b*c := Nat.mul_dvd_mul hb' hc'
    omega
  have he := reverse_cost hx hy hz h4
  have hcost : p*4+(b+d)*(b*c) ≤ (b+d)*R := by
    linarith only [he,Nat.mul_le_mul_left d hX,Nat.mul_le_mul_left b hZ,
      Nat.mul_le_mul_left (b+d) hY]
  have hg := reverse_square hb hd
    ((Nat.mul_le_mul_right d hba).trans h.le) hcost
  omega

/-- The ordered smaller/larger-factor sequence is convex, with equality
    allowed. This is a global statement, not a short-box condition. -/
theorem ordered_factors_112 {k n i j l p r s q t u : ℕ}
    (hk : 112 ≤ k) (hi : Decomp n k i p q) (hj : Decomp n k j r t)
    (hl : Decomp n k l s u) (hpr : p < r) (hrs : r < s) :
    (r-p)*(t-u) ≤ (q-t)*(s-r) := by
  have htq := (cross_order (by omega) hi hj hpr).2
  have hut := (cross_order (by omega) hj hl hrs).2
  obtain ⟨hi,hp,hq,hz,_,hx⟩ := hi
  obtain ⟨_,hr,ht,_,_,hy⟩ := hj
  obtain ⟨hl,hs,hu,_,hsu,hz'⟩ := hl
  have hA := (limit k (by omega)).1
  have hb := (preCut_range (by omega : 64 ≤ k)).1
  have h1 := hp.eq_two_or_odd.resolve_left (by omega)
  have h2 := hr.eq_two_or_odd.resolve_left (by omega)
  have h3 := hs.eq_two_or_odd.resolve_left (by omega)
  have h4 := hq.eq_two_or_odd.resolve_left (by omega)
  have h5 := ht.eq_two_or_odd.resolve_left (by omega)
  have h6 := hu.eq_two_or_odd.resolve_left (by omega)
  have hh : (bound k-3+4)^2 < 32*p := by
    rw [show bound k-3+4=bound k+1 by omega]
    exact (curvature_scale hk).trans_le (by omega)
  refine no_reverse (n := n) (X := label i) (Y := label j) (Z := label l)
    (q := u) ?_ ?_ ?_ ?_ (odd_label j).1 ?_ (by omega) (by omega) hh
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · rwa [Nat.add_sub_of_le hut.le, Nat.add_sub_of_le htq.le]
  · rwa [Nat.add_sub_of_le hpr.le,Nat.add_sub_of_le hut.le]
  · rwa [Nat.add_sub_of_le hpr.le,Nat.add_sub_of_le hrs.le]
  · have := label_le (k := k) (by omega) hi
    omega
  · have := label_le (k := k) (by omega) hl
    omega

#print axioms ordered_factors_112
#print axioms curvature_scale
#print axioms reverse_square
#print axioms no_reverse
end Josephus
end

section
namespace Josephus

theorem four_prod (x y : ℕ) : 4*x*y ≤ (x+y)^2 := by
  rcases le_total x y with h|h
  · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le h
    rw [hd]
    linarith only [Nat.zero_le (d^2)]
  · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le h
    rw [hd]
    linarith only [Nat.zero_le (d^2)]

theorem sum_of_gaps {a b c d : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (hd : 2 ≤ d)
    (ht : a*d ≤ b*c) :
    4*((a+c)*(b+d)) ≤ (b*c+4)^2 := by
  have h1 : 4 ≤ a*b := Nat.mul_le_mul ha hb
  have h2 : 4 ≤ c*d := Nat.mul_le_mul hc hd
  obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le h1
  obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le h2
  have h3 : 4*(a*b+c*d) ≤ a*b*(c*d)+16 := by
    rw [hx,hy]
    linarith only [Nat.zero_le (x*y)]
  have he := Nat.mul_le_mul_right (b*c) ht
  linarith only [h3,he,ht]

theorem reverse_face {n X Y Z p q a b c d R s : ℕ}
    (hx : n = X+p*(q+c+a)) (hy : n = Y+(p+b)*(q+c)) (hz : n = Z+(p+b+d)*q)
    (hX : X ≤ 3+R) (hY : 3 ≤ Y) (hZ : Z ≤ 3+R)
    (hb : 2 ≤ b) (hs : a*d+s ≤ b*c) :
    b*c ≤ R ∧ s*(p+b) ≤ (b+d)*(R+s-b*c) := by
  have he := reverse_cost hx hy hz hs
  have hh : p*s+(b+d)*(b*c) ≤ (b+d)*R := by
    linarith only [he,Nat.mul_le_mul_left d hX,Nat.mul_le_mul_left b hZ,
      Nat.mul_le_mul_left (b+d) hY]
  have ht : b*c ≤ R := Nat.le_of_mul_le_mul_left
    (show (b+d)*(b*c) ≤ (b+d)*R by omega) (by omega)
  refine ⟨ht,?_⟩
  suffices h : s*(p+b)+(b+d)*(b*c) ≤ (b+d)*(R+s-b*c)+(b+d)*(b*c) by omega
  rw [← mul_add (b+d),Nat.sub_add_cancel (by omega : b*c ≤ R+s)]
  linarith only [hh,Nat.zero_le (s*d)]

/-- Swapping the factor axes was suggested by the GN54 refutation desk.
    Combining both directions uses the actual middle product n-Y. -/
theorem reverse_joint {n X Y Z p q a b c d R s : ℕ}
    (hx : n = X+p*(q+c+a)) (hy : n = Y+(p+b)*(q+c)) (hz : n = Z+(p+b+d)*q)
    (hX : X ≤ 3+R) (hY : 3 ≤ Y) (hZ : Z ≤ 3+R)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (hd : 2 ≤ d)
    (hs : a*d+s ≤ b*c) :
    64*s^2*((p+b)*(q+c)) ≤ (R+s+4)^4 := by
  obtain ⟨ht,h1⟩ := reverse_face hx hy hz hX hY hZ hb hs
  have h2 := (reverse_face (n := n) (p := q) (q := p)
    (a := d) (b := c) (c := b) (d := a) (X := Z) (Y := Y) (Z := X)
    (by rw [hz,mul_comm (p+b+d)]) (by rw [hy,mul_comm (p+b)])
    (by rw [hx,mul_comm p]) hZ hY hX hc
    (s := s) (by rwa [mul_comm d a,mul_comm c b])).2
  rw [mul_comm c b,add_comm c a] at h2
  let w := R+s-b*c
  have h3 : (b*c+4)+w = R+s+4 := by unfold w; omega
  have h4 := four_prod (b*c+4) w
  rw [h3] at h4
  have h5 := Nat.pow_le_pow_left h4 2
  have h6 := Nat.mul_le_mul_right (w^2) (sum_of_gaps ha hb hc hd (by omega : a*d ≤ b*c))
  have h7 : s*(p+b)*(s*(q+c)) ≤ (b+d)*w*((a+c)*w) := Nat.mul_le_mul h1 h2
  linarith only [h5,h6,h7]

set_option maxHeartbeats 1800000 in
theorem curve86_finite {k : ℕ} (hk : 86 ≤ k) (hu : k < 112) :
    (bound k-3+4+4)^4 + 1024*bound k < 1024*2^k := by
  interval_cases k <;> decide

theorem ordered_factors_86 {k n i j l p r s q t u : ℕ}
    (hk : 86 ≤ k) (hn : 2^k ≤ n) (hi : Decomp n k i p q) (hj : Decomp n k j r t)
    (hl : Decomp n k l s u) (hpr : p < r) (hrs : r < s) :
    (r-p)*(t-u) ≤ (q-t)*(s-r) := by
  by_cases h : 112 ≤ k
  · exact ordered_factors_112 h hi hj hl hpr hrs
  by_contra! ht
  have hscale := curve86_finite hk (by omega)
  have htq := (cross_order (by omega) hi hj hpr).2
  have hut := (cross_order (by omega) hj hl hrs).2
  obtain ⟨hi,hp,hq,hz,_,hx⟩ := hi
  obtain ⟨hj,hr,ht',_,_,hy⟩ := hj
  obtain ⟨hl,hs,hu,_,hsu,hz'⟩ := hl
  have hA := (limit k (by omega)).1
  have hb := (preCut_range (by omega : 64 ≤ k)).1
  have h1 := hp.eq_two_or_odd.resolve_left (by omega)
  have h2 := hr.eq_two_or_odd.resolve_left (by omega)
  have h3 := hs.eq_two_or_odd.resolve_left (by omega)
  have h4 := hq.eq_two_or_odd.resolve_left (by omega)
  have h5 := ht'.eq_two_or_odd.resolve_left (by omega)
  have h6 := hu.eq_two_or_odd.resolve_left (by omega)
  have hΔ : (q-t)*(s-r)+4 ≤ (r-p)*(t-u) := by
    have : 4 ∣ (q-t)*(s-r) := Nat.mul_dvd_mul (by omega : 2 ∣ q-t) (by omega : 2 ∣ s-r)
    have : 4 ∣ (r-p)*(t-u) := Nat.mul_dvd_mul (by omega : 2 ∣ r-p) (by omega : 2 ∣ t-u)
    omega
  have hu1 := label_le (k := k) (by omega) hi
  have hu2 := label_le (k := k) (by omega) hj
  have hu3 := label_le (k := k) (by omega) hl
  have hh := reverse_joint (n := n) (X := label i) (Y := label j) (Z := label l)
    (p := p) (q := u) (R := bound k-3)
    (by rwa [Nat.add_sub_of_le hut.le, Nat.add_sub_of_le htq.le])
    (by rwa [Nat.add_sub_of_le hpr.le,Nat.add_sub_of_le hut.le])
    (by rwa [Nat.add_sub_of_le hpr.le,Nat.add_sub_of_le hrs.le])
    (by omega) (odd_label j).1 (by omega)
    (by omega) (by omega) (by omega) (by omega) hΔ
  rw [Nat.add_sub_of_le hpr.le,Nat.add_sub_of_le hut.le] at hh
  omega

#print axioms ordered_factors_86
#print axioms reverse_joint
end Josephus
end

-- GN54 josephus-refute contributions: All47.lean and ImprovedRange.lean.

section
open Nat Finset
namespace All47
theorem local_weight (t d : ℕ) :
    12*t/d + t/d ≤ 1 + 6*t/d + 4*t/d + 3*t/d := by
  have aux (j : ℕ) : 12*t/d/j = 12*t/j/d := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm d j]
  have h1 := aux 12
  have h2 := aux 2
  have h3 := aux 3
  have h4 := aux 4
  rw [show 12*t/12=t by omega] at h1
  rw [show 12*t/2=6*t by omega] at h2
  rw [show 12*t/3=4*t by omega] at h3
  rw [show 12*t/4=3*t by omega] at h4
  generalize 12*t/d = x at *
  omega

theorem ratio (t : ℕ) :
    (12*t)! * t ! ≤ lcmUpto (12*t) * (6*t)! * (4*t)! * (3*t)! := by
  have hpos := lcmUpto_pos (12*t)
  apply Nat.le_of_dvd (by positivity)
  rw [← factorization_prime_le_iff_dvd (by positivity) (by positivity)]
  intro p hp
  let b := Nat.log p (12*t)+1
  have hh (a : ℕ) (ha : a ≤ 12*t) : Nat.log p a < b :=
    Nat.lt_succ_of_le (Nat.log_mono_right ha)
  have hl := lcmUpto_ne_zero (12*t)
  rw [Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (a:=lcmUpto (12*t) * (6*t)! * (4*t)!) (by positivity) (by positivity),
      Nat.factorization_mul (a:=lcmUpto (12*t) * (6*t)!) (by positivity) (by positivity),
      Nat.factorization_mul hl (by positivity)]
  simp only [Finsupp.add_apply, factorization_lcmUpto _ hp,
    factorization_factorial hp (hh (12*t) le_rfl),factorization_factorial hp (hh t (by omega)),
    factorization_factorial hp (hh (6*t) (by omega)),factorization_factorial hp (hh (4*t) (by omega)),
    factorization_factorial hp (hh (3*t) (by omega))]
  have h := sum_le_sum (s:=Ico 1 b) (fun i _ => local_weight t (p^i))
  simp only [sum_add_distrib,sum_const,smul_eq_mul,mul_one,Nat.card_Ico] at h
  exact h

theorem split_choose (m n a b : ℕ) :
    m.choose a * n.choose b ≤ (m+n).choose (a+b) := by
  rw [add_choose_eq]
  exact single_le_sum (f:=fun ij : ℕ × ℕ => m.choose ij.1 * n.choose ij.2)
    (fun _ _ => Nat.zero_le _) (mem_antidiagonal.mpr (rfl : a+b=a+b) : (a,b) ∈ antidiagonal (a+b))

theorem blocks (b : ℕ) : 5^(6*b) ≤ (3*(6*b)).choose (6*b) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [mul_add,mul_one,mul_add,pow_add]
    exact (Nat.mul_le_mul ih (by decide : 5^6 ≤ (3*6 : ℕ).choose 6)).trans (split_choose _ _ _ _)

theorem improved (t : ℕ) :
    (12*t).choose (6*t) * (3*t).choose t ≤ lcmUpto (12*t) := by
  have h1 := add_choose_mul_factorial_mul_factorial (6*t) (6*t)
  have h2 := add_choose_mul_factorial_mul_factorial (4*t) (2*t)
  have h3 := add_choose_mul_factorial_mul_factorial (2*t) t
  have h4 := split_choose (3*t) (3*t) t t
  rw [show 6*t+6*t=12*t by omega] at h1
  rw [show 4*t+2*t=6*t by omega] at h2
  rw [show 2*t+t=3*t by omega] at h3
  rw [show 3*t+3*t=6*t by omega,show t+t=2*t by omega] at h4
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (6*t)! * (4*t)! * (3*t)!)
  calc
    _ = (12*t).choose (6*t) * (6*t)! * (((3*t).choose t * (3*t).choose t) * (4*t)! * (2*t)!) * t ! := by
      rw [← h3]
      ring
    _ ≤ (12*t).choose (6*t) * (6*t)! * ((6*t).choose (2*t) * (4*t)! * (2*t)!) * t ! := by gcongr
    _ = (12*t)! * t ! := by rw [h2,h1]
    _ ≤ _ := by simpa only [mul_assoc] using ratio t


theorem raised (b : ℕ) (hb : 0 < b) :
    2^(171*b) ≤ (6*(12*b))*lcmUpto (12*(12*b)) := by
  have h1 := four_pow_lt_mul_centralBinom (6*(12*b)) (by omega)
  rw [centralBinom_eq_two_mul_choose,show 2*(6*(12*b))=12*(12*b) by omega] at h1
  have h2 := blocks (2*b)
  rw [show 6*(2*b)=12*b by omega] at h2
  have h3 : 2^(27*b) ≤ 5^(12*b) := by
    rw [show 27*b=9*(3*b) by omega,show 12*b=4*(3*b) by omega,pow_mul 2 9 (3*b),pow_mul 5 4 (3*b)]
    exact Nat.pow_le_pow_left (by decide : 2^9 ≤ 5^4) _
  rw [show 171*b=2*(6*(12*b))+27*b by omega,pow_add,pow_mul]
  refine (Nat.mul_le_mul h1.le (h3.trans h2)).trans ?_
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (improved _)

theorem lower_pi (b y : ℕ) (hb : 0 < b) (hcap : 12*(12*b) ≤ 2^y) :
    171*b ≤ y + (12*(12*b)).primeCounting * y := by
  have hx := raised b hb
  have hpos := lcmUpto_pos (12*(12*b))
  have hlog := Real.log_le_log (by positivity : (0:ℝ)<(2:ℝ)^(171*b))
    (show (2:ℝ)^(171*b) ≤ ((6*(12*b) : ℕ):ℝ) * ((lcmUpto (12*(12*b)) : ℕ):ℝ)
     by exact_mod_cast hx)
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
      ← Chebyshev.psi_eq_log_lcmUpto] at hlog
  have hu : Real.log ((12*(12*b):ℕ):ℝ) ≤ (y:ℝ)*Real.log 2 := by
    have h := Real.log_le_log (by positivity : (0:ℝ)<((12*(12*b):ℕ):ℝ))
      (show ((12*(12*b):ℕ):ℝ) ≤ (2:ℝ)^y by exact_mod_cast hcap)
    rw [Real.log_pow] at h
    exact h
  have hv := Real.log_le_log (by positivity : (0:ℝ)<((6*(12*b):ℕ):ℝ))
      (show ((6*(12*b):ℕ):ℝ) ≤ ((12*(12*b):ℕ):ℝ) by exact_mod_cast (by omega : 6*(12*b)≤12*(12*b)))
  have hpsi := Chebyshev.psi_le_primeCounting_mul_log (12*(12*b))
  have h := hlog.trans (add_le_add (hv.trans hu) (hpsi.trans (mul_le_mul_of_nonneg_left hu (by positivity))))
  rw [← mul_assoc, ← add_mul] at h
  have hle := le_of_mul_le_mul_right h (Real.log_pos (by norm_num : (1:ℝ)<2))
  exact_mod_cast hle

theorem count : 49^3 < Nat.primeCounting (2^21) := by
  have h := lower_pi 14563 21 (by decide) (by decide)
  have hm := Nat.monotone_primeCounting (by decide : 12*(12*14563) ≤ 2^21)
  omega


theorem poly (u : ℕ) :
    (22+2*u) + (54+5*u)^3 * (22+2*u) < 171*(29126*4^u) := by
  induction u with
  | zero => norm_num
  | succ u ih =>
    rw [pow_succ 4 u]
    have h := Nat.mul_lt_mul_of_pos_right ih (by decide : 0<4)
    nlinarith [show 0 ≤ u^2 by positivity,show 0 ≤ u^3 by positivity,show 0 ≤ u^4 by positivity]

theorem high (u : ℕ) :
    (54+5*u)^3 < Nat.primeCounting (2^(22+2*u)) := by
  have hc : 12*(12*(29126*4^u)) ≤ 2^(22+2*u) := by
    rw [pow_add,pow_mul]
    simpa only [mul_assoc,show (2:ℕ)^2=4 by rfl] using
      Nat.mul_le_mul_right (4^u) (by decide : 12*(12*29126) ≤ 2^22)
  have hp := lower_pi (29126*4^u) (22+2*u) (by positivity) hc
  by_contra! h
  have he := Nat.mul_le_mul_right (22+2*u) ((Nat.monotone_primeCounting hc).trans h)
  have hh := poly u
  omega

def cutoff (k : ℕ) := 2^((2*(k+1)+4)/5)

theorem many {k : ℕ} (hk : 47 ≤ k) : k^3 < Nat.primeCounting (2*cutoff k) := by
  have aux (d : ℕ) (hd : d ≤ (2*(k+1)+4)/5) :
      2^(d+1) ≤ 2*cutoff k := by
    rw [pow_succ,mul_comm 2]
    exact Nat.mul_le_mul_right 2 (Nat.pow_le_pow_right (by decide) hd)
  by_cases h : k ≤ 49
  · exact (Nat.pow_le_pow_left h 3).trans_lt
      (count.trans_le (Nat.monotone_primeCounting (aux 20 (by omega))))
  · let u := (k-50)/5
    have hk' : k ≤ 54+5*u := by unfold u;omega
    have hd := aux (21+2*u) (by unfold u;omega)
    rw [show 21+2*u+1=22+2*u by omega] at hd
    exact (Nat.pow_le_pow_left hk' 3).trans_lt
      ((high u).trans_le (Nat.monotone_primeCounting hd))

theorem seat_range {k v : ℕ} (hk : 47 ≤ k) (hv : v < k^3) :
    Nat.nth Nat.Prime (v+1) ≤ 2*cutoff k := by
  by_contra! h
  have h1 := Nat.monotone_primeCounting' (show 2*cutoff k+1 ≤ Nat.nth Nat.Prime (v+1) from h)
  rw [← Nat.primeCounting_eq_primeCounting'_succ, Nat.primeCounting'_nth_eq] at h1
  have h3 := many hk
  omega

#print axioms seat_range

noncomputable def value (v : ℕ) := Nat.nth Nat.Prime (v+1)

theorem singleton_from_47 {k n p : ℕ} (hk : 47 ≤ k)
    (hpp : Nat.Prime p) (hp : cutoff k < p) (V : Finset ℕ) (hV : V ⊆ range (k^3)) (t : ℕ → ℕ) :
    ((V.filter fun v => value v % p = n % p).image t).card ≤ 1 := by
  have hpos : 1 < cutoff k := by
    unfold cutoff
    exact Nat.one_lt_pow (by omega) (by decide)
  have limits (v : ℕ) (hv : v ∈ V) :
      3 ≤ value v ∧ value v ≤ 2*cutoff k ∧ value v % 2 = 1 := by
    have hx : v+1+2 ≤ value v := Nat.add_two_le_nth_prime _
    have hy : (value v).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
    exact ⟨by omega,seat_range hk (mem_range.mp (hV hv)),hy.eq_two_or_odd.resolve_left (by omega)⟩
  apply card_image_le.trans
  apply Finset.card_le_one.mpr
  intro a ha b hb
  obtain ⟨ha,hea⟩ := mem_filter.mp ha
  obtain ⟨hb,heb⟩ := mem_filter.mp hb
  obtain ⟨la,ua,oa⟩ := limits a ha
  obtain ⟨lb,ub,ob⟩ := limits b hb
  have hc : Nat.Coprime 2 p := by
    exact (Nat.coprime_primes Nat.prime_two hpp).mpr (by omega)
  have he : value a ≡ value b [MOD 2*p] :=
    (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨oa.trans ob.symm,hea.trans heb.symm⟩
  have eq := he.eq_of_lt_of_lt (by omega) (by omega)
  have ha' := congrArg Nat.primeCounting' eq
  unfold value at ha'
  rw [Nat.primeCounting'_nth_eq,Nat.primeCounting'_nth_eq] at ha'
  omega

#print axioms singleton_from_47
end All47
end

section
open Nat All47
namespace ImprovedRange

theorem blocks30 (b : ℕ) :
    2^(30*b) ≤ (3*(12*b)).choose (12*b) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [mul_add,mul_one,mul_add,pow_add]
    have e : 2^30 ≤ (3*12 : ℕ).choose 12 := by
      apply le_of_mul_le_mul_right _ (by positivity : 0 < (24:ℕ)! * (12:ℕ)!)
      rw [← mul_assoc _ (24:ℕ)! (12:ℕ)!, ← mul_assoc _ (24:ℕ)! (12:ℕ)!, show 3*12=24+12 by rfl,add_choose_mul_factorial_mul_factorial]
      norm_num [Nat.factorial]
    exact (Nat.mul_le_mul ih e).trans (split_choose _ _ _ _)

theorem raised (b : ℕ) (hb : 0 < b) :
    2^(174*b) ≤ (6*(12*b))*lcmUpto (12*(12*b)) := by
  have h1 := four_pow_lt_mul_centralBinom (6*(12*b)) (by omega)
  rw [centralBinom_eq_two_mul_choose,show 2*(6*(12*b))=12*(12*b) by omega] at h1
  have h2 := blocks30 b
  rw [show 174*b=2*(6*(12*b))+30*b by omega,pow_add,pow_mul]
  refine (Nat.mul_le_mul h1.le (h2)).trans ?_
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (improved _)

theorem lower_pi (b y : ℕ) (hb : 0 < b) (hcap : 12*(12*b) ≤ 2^y) :
    174*b ≤ y + (12*(12*b)).primeCounting * y := by
  have hx := raised b hb
  have hpos := lcmUpto_pos (12*(12*b))
  have hlog := Real.log_le_log (by positivity : (0:ℝ)<(2:ℝ)^(174*b))
    (show (2:ℝ)^(174*b) ≤ ((6*(12*b) : ℕ):ℝ) * ((lcmUpto (12*(12*b)) : ℕ):ℝ)
     by exact_mod_cast hx)
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
      ← Chebyshev.psi_eq_log_lcmUpto] at hlog
  have hu : Real.log ((12*(12*b):ℕ):ℝ) ≤ (y:ℝ)*Real.log 2 := by
    have h := Real.log_le_log (by positivity : (0:ℝ)<((12*(12*b):ℕ):ℝ))
      (show ((12*(12*b):ℕ):ℝ) ≤ (2:ℝ)^y by exact_mod_cast hcap)
    rw [Real.log_pow] at h
    exact h
  have hv := Real.log_le_log (by positivity : (0:ℝ)<((6*(12*b):ℕ):ℝ))
      (show ((6*(12*b):ℕ):ℝ) ≤ ((12*(12*b):ℕ):ℝ) by exact_mod_cast (by omega : 6*(12*b)≤12*(12*b)))
  have hpsi := Chebyshev.psi_le_primeCounting_mul_log (12*(12*b))
  have h := hlog.trans (add_le_add (hv.trans hu) (hpsi.trans (mul_le_mul_of_nonneg_left hu (by positivity))))
  rw [← mul_assoc, ← add_mul] at h
  have hle := le_of_mul_le_mul_right h (Real.log_pos (by norm_num : (1:ℝ)<2))
  exact_mod_cast hle


def blocksNeeded (k : ℕ) := 24*(k^3+1)/174+1
def cap (k : ℕ) := 144*blocksNeeded k

theorem many80 {k : ℕ} (_hk : 80 ≤ k) (hl : k ≤ 85) :
    k^3 < Nat.primeCounting (cap k) := by
  have hb : 0 < blocksNeeded k := Nat.succ_pos _
  have hcap : 12*(12*blocksNeeded k) ≤ 2^24 := by
    have hh := Nat.pow_le_pow_left hl 3
    unfold blocksNeeded
    omega
  have h := lower_pi (blocksNeeded k) 24 hb hcap
  rw [← mul_assoc 12 12] at h
  change 174*blocksNeeded k ≤ 24 + Nat.primeCounting (cap k) * 24 at h
  generalize Nat.primeCounting (cap k) = t at *
  unfold blocksNeeded at h
  omega

theorem labels80 {k v : ℕ} (hk : 80 ≤ k) (hl : k ≤ 85) (hv : v < k^3) :
    Nat.nth Nat.Prime (v+1) ≤ cap k := by
  by_contra! h
  have h1 := Nat.monotone_primeCounting' (show cap k+1 ≤ Nat.nth Nat.Prime (v+1) from h)
  rw [← Nat.primeCounting_eq_primeCounting'_succ, Nat.primeCounting'_nth_eq] at h1
  have h3 := many80 hk hl
  omega

theorem scale84 {k : ℕ} (hk : 84 ≤ k) (hl : k ≤ 85) :
    (cap k + 8)^4 < 1024*(2^k-cap k) := by
  interval_cases k <;> decide

theorem scale80 {k : ℕ} (hk : 80 ≤ k) (hl : k ≤ 85) :
    (cap k + 16)^4 < 9216*(2^k-cap k) := by
  interval_cases k <;> decide

#print axioms labels80
#print axioms scale84
#print axioms scale80
end ImprovedRange
end

section
namespace Josephus

theorem prime_mod_three {p : ℕ} (hp : p.Prime) (h : 3 < p) : p%3 ≠ 0 := by
  intro he
  have := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero he)
  omega

theorem ordered_factors_80 {k n i j l p r s q t u : ℕ}
    (hk : 80 ≤ k) (hn : 2^k ≤ n) (hi : Decomp n k i p q) (hj : Decomp n k j r t)
    (hl : Decomp n k l s u) (hpr : p < r) (hrs : r < s)
    (h3 : 84 ≤ k ∨ (n%3 ≠ 0 ∧ 3 < label i ∧ 3 < label j ∧ 3 < label l)) :
    (r-p)*(t-u) ≤ (q-t)*(s-r) := by
  by_cases h : 86 ≤ k
  · exact ordered_factors_86 h hn hi hj hl hpr hrs
  by_contra! ht
  have htq := (cross_order (by omega) hi hj hpr).2
  have hut := (cross_order (by omega) hj hl hrs).2
  obtain ⟨hi,hp,hq,hz,_,hx⟩ := hi
  obtain ⟨hj,hr,ht',_,_,hy⟩ := hj
  obtain ⟨hl,hs,hu,_,hsu,hz'⟩ := hl
  have hA := (limit k (by omega)).1
  have hb := (preCut_range (by omega : 64 ≤ k)).1
  have h1 := hp.eq_two_or_odd.resolve_left (by omega)
  have h2 := hr.eq_two_or_odd.resolve_left (by omega)
  have h3' := hs.eq_two_or_odd.resolve_left (by omega)
  have h4 := hq.eq_two_or_odd.resolve_left (by omega)
  have h5 := ht'.eq_two_or_odd.resolve_left (by omega)
  have h6 := hu.eq_two_or_odd.resolve_left (by omega)
  let A := ImprovedRange.cap k
  have hu1 : label i ≤ A := ImprovedRange.labels80 hk (by omega) hi
  have hu2 : label j ≤ A := ImprovedRange.labels80 hk (by omega) hj
  have hu3 : label l ≤ A := ImprovedRange.labels80 hk (by omega) hl
  have hh (g : ℕ) (hg : (q-t)*(s-r)+g ≤ (r-p)*(t-u)) :
      64*g^2*(r*t) ≤ (A+g+4)^4 := by
    have he := reverse_joint (n := n) (X := label i) (Y := label j) (Z := label l)
      (p := p) (q := u) (R := A)
      (by rwa [Nat.add_sub_of_le hut.le, Nat.add_sub_of_le htq.le])
      (by rwa [Nat.add_sub_of_le hpr.le,Nat.add_sub_of_le hut.le])
      (by rwa [Nat.add_sub_of_le hpr.le,Nat.add_sub_of_le hrs.le])
      (by omega) (odd_label j).1 (by omega)
      (by omega) (by omega) (by omega) (by omega) hg
    rwa [Nat.add_sub_of_le hpr.le,Nat.add_sub_of_le hut.le] at he
  rcases h3 with hk'|⟨hn3,hx3,hy3,hz3⟩
  · have : 4 ∣ (q-t)*(s-r) := Nat.mul_dvd_mul (by omega : 2 ∣ q-t) (by omega : 2 ∣ s-r)
    have : 4 ∣ (r-p)*(t-u) := Nat.mul_dvd_mul (by omega : 2 ∣ r-p) (by omega : 2 ∣ t-u)
    have hle : 1024*(r*t) ≤ (A+8)^4 := hh 4 (by omega)
    have hlt : (A+8)^4 < 1024*(2^k-A) := ImprovedRange.scale84 hk' (by omega)
    omega
  · have hlab (v : ℕ) (hv : 3 < label v) : label v%3 ≠ 0 :=
      prime_mod_three (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _) hv
    have hx' := residue_three hn3 (hlab i hx3) (prime_mod_three hp (by omega))
      (prime_mod_three hq (by omega)) hx
    have hy' := residue_three hn3 (hlab j hy3) (prime_mod_three hr (by omega))
      (prime_mod_three ht' (by omega)) hy
    have hz'' := residue_three hn3 (hlab l hz3) (prime_mod_three hs (by omega))
      (prime_mod_three hu (by omega)) hz'
    have hgap := twelve_gap (p := p) (q := u) (a := q-t) (b := r-p)
      (c := t-u) (d := s-r) (n := n)
      (by rwa [Nat.add_sub_of_le hut.le,Nat.add_sub_of_le htq.le])
      (by rwa [Nat.add_sub_of_le hpr.le,Nat.add_sub_of_le hut.le])
      (by rwa [Nat.add_sub_of_le hpr.le,Nat.add_sub_of_le hrs.le])
      (by omega) (by omega) (by omega) (by omega) ht
    have hle : 9216*(r*t) ≤ (A+16)^4 := hh 12 hgap
    have hlt : (A+16)^4 < 9216*(2^k-A) := ImprovedRange.scale80 hk (by omega)
    omega

theorem ordered_factors_84 {k n i j l p r s q t u : ℕ}
    (hk : 84 ≤ k) (hn : 2^k ≤ n) (hi : Decomp n k i p q) (hj : Decomp n k j r t)
    (hl : Decomp n k l s u) (hpr : p < r) (hrs : r < s) :
    (r-p)*(t-u) ≤ (q-t)*(s-r) :=
  ordered_factors_80 (by omega) hn hi hj hl hpr hrs (Or.inl hk)

#print axioms ordered_factors_80
#print axioms ordered_factors_84
end Josephus
end
end

section
open Finset
namespace Josephus

theorem dyadic_lower (m : ℕ) (hm : 2 ≤ m) :
    2^m ≤ m * Nat.primeCounting (2^m) := by
  have hl : 4 ≤ (2:ℕ)^m := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hm
  have h := Chebyshev.pi_ge_of_four_le hl
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  push_cast at h
  rw [Real.log_pow] at h
  have hm' : 0 < (m : ℝ) := by positivity
  have hu := (div_le_iff₀ (mul_pos hm' hlog)).mp h
  have ht : (2:ℝ)^m ≤ (m : ℝ)*Nat.primeCounting (2^m) := by
    apply le_of_mul_le_mul_right _ hlog
    linarith only [hu]
  exact_mod_cast ht

theorem dyadic_upper (r : ℕ) (hr : 2 ≤ r) :
    (2*r) * Nat.primeCounting (2^(2*r)) ≤ 5*2^(2*r) := by
  have hg : 2*r ≤ 2^r := by
    induction r, hr using Nat.le_induction with
    | base => decide
    | succ j hj ih =>
      rw [pow_succ]
      omega
  have hx : 1 < (2:ℝ)^(2*r) := one_lt_pow₀ (by norm_num) (by omega)
  have h := Chebyshev.pi_le_log4_mul_div hx
  rw [show (2:ℝ)^(2*r) = ((2:ℝ)^r)^2 by ring, Real.sqrt_sq (by positivity),
    Real.log_pow, show (4:ℝ)=2^2 by norm_num, Real.log_pow] at h
  rw [show ((2:ℝ)^r)^2 = (2:ℝ)^(2*r) by ring,
      show ⌊(2:ℝ)^(2*r)⌋₊ = (2:ℕ)^(2*r) by
        rw [show (2:ℝ)^(2*r) = ((2^(2*r):ℕ):ℝ) by push_cast; rfl, Nat.floor_natCast]] at h
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hr' : 0 < (r : ℝ) := by positivity
  have he : ((2:ℕ):ℝ)*Real.log 2*(2:ℝ)^(2*r) / ((r:ℝ)*Real.log 2) =
      2*(2:ℝ)^(2*r)/(r:ℝ) := by push_cast; field_simp
  rw [he,← sub_le_iff_le_add,le_div_iff₀ hr'] at h
  have h1 : (2:ℝ)*r ≤ (2:ℝ)^r := by exact_mod_cast hg
  have h2 := mul_le_mul_of_nonneg_right h1 (show (0:ℝ) ≤ (2:ℝ)^r by positivity)
  have ht : (2:ℝ)*r*Nat.primeCounting (2^(2*r)) ≤ 5*(2:ℝ)^(2*r) := by
    rw [show (2:ℝ)^(2*r)=(2:ℝ)^r*(2:ℝ)^r by ring] at h ⊢
    linarith
  exact_mod_cast ht

def bin (e : ℕ) :=
  Nat.primesBelow (2^(e+8)+1) \ Nat.primesBelow (2^e+1)

theorem mem_bin {p e : ℕ} :
    p ∈ bin e ↔ p.Prime ∧ 2^e < p ∧ p ≤ 2^(e+8) := by
  simp only [bin,mem_sdiff,Nat.mem_primesBelow]
  grind

theorem bin_lower {e K : ℕ} (he : 8 ≤ e) (heven : 2 ∣ e) (hu : e+8 ≤ K) :
    2^(e+8) ≤ (2*K)*(bin e).card := by
  have hl := dyadic_lower (e+8) (by omega)
  have hc : e * Nat.primeCounting (2^e) ≤ 5*2^e := by
    obtain ⟨r,hr⟩ := heven
    rw [hr]
    exact dyadic_upper r (by omega)
  have hh : Nat.primeCounting (2^(e+8)) ≤ (bin e).card + Nat.primeCounting (2^e) := by
    rw [Nat.primeCounting_eq_primeCounting'_succ,Nat.primeCounting_eq_primeCounting'_succ,
      ← Nat.primesBelow_card_eq_primeCounting',← Nat.primesBelow_card_eq_primeCounting']
    exact card_le_card_sdiff_add_card
  have h1 := Nat.mul_le_mul_left (e+8) hh
  have h2 := Nat.mul_le_mul_right (Nat.primeCounting (2^e)) (show e+8 ≤ 2*e by omega)
  have h3 := Nat.mul_le_mul_right (bin e).card hu
  rw [mul_add (e+8)] at h1
  rw [mul_assoc] at h2
  rw [pow_add] at hl h1 ⊢
  rw [mul_assoc]
  omega

#print axioms dyadic_lower
#print axioms dyadic_upper
#print axioms bin_lower
end Josephus
end

section
open Finset
namespace Josephus

def lowExp (t j : ℕ) := 104*t+8*j
def highExp (t j : ℕ) := 152*t-8*j-16

def boxPairs (t j : ℕ) := bin (lowExp t j) ×ˢ bin (highExp t j)
def pairPool (t : ℕ) := (range (2*t)).biUnion (boxPairs t)
def events (t : ℕ) := range ((240*t)^3) ×ˢ pairPool t
noncomputable def eventInput (x : ℕ × ℕ × ℕ) := label x.1 + x.2.1*x.2.2

theorem pair_count {t j : ℕ} (_ht : 16 ≤ t) (hj : j < 2*t) :
    2^(256*t) ≤ (2*(256*t))^2*(boxPairs t j).card := by
  have h1 := bin_lower (e := lowExp t j) (K := 256*t)
    (by unfold lowExp; omega) (by unfold lowExp; omega) (by unfold lowExp; omega)
  have h2 := bin_lower (e := highExp t j) (K := 256*t)
    (by unfold highExp; omega) (by unfold highExp; omega) (by unfold highExp; omega)
  have hh := Nat.mul_le_mul h1 h2
  rw [← pow_add, show lowExp t j+8+(highExp t j+8)=256*t by unfold lowExp highExp; omega] at hh
  rw [boxPairs,card_product,sq]
  exact hh.trans_eq (by ring)

theorem pool_count {t : ℕ} (ht : 16 ≤ t) :
    (2*t)*2^(256*t) ≤ (2*(256*t))^2*(pairPool t).card := by
  have hd : (↑(range (2*t)) : Set ℕ).PairwiseDisjoint (boxPairs t) := by
    intro j _ l _ hne
    apply disjoint_left.mpr
    intro x hx hy
    have h1 := mem_bin.mp (mem_product.mp hx).1
    have h2 := mem_bin.mp (mem_product.mp hy).1
    rcases lt_or_gt_of_ne hne with h|h
    · exact (not_lt.mpr (h1.2.2.trans (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
        (show lowExp t j+8 ≤ lowExp t l by unfold lowExp; omega)))) h2.2.1
    · exact (not_lt.mpr (h2.2.2.trans (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
        (show lowExp t l+8 ≤ lowExp t j by unfold lowExp; omega)))) h1.2.1
  rw [pairPool,card_biUnion hd,mul_sum]
  calc
    _ = ∑ _j ∈ range (2*t), (2:ℕ)^(256*t) := by simp
    _ ≤ _ := sum_le_sum fun j h => pair_count ht (mem_range.mp h)

theorem event_count {t : ℕ} (ht : 16 ≤ t) :
    2^(256*t+1)*(50*t^2) ≤ (events t).card := by
  rw [events,card_product,card_range]
  have h := Nat.mul_le_mul_left ((240*t)^3) (pool_count ht)
  have h0 : 0 < t := by omega
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (2*(256*t))^2)
  rw [pow_succ (2:ℕ) (256*t)]
  linarith only [h,Nat.zero_le (2^(256*t)*t^4)]

theorem box_range {t p q : ℕ} (ht : 16 ≤ t) (h : (p,q) ∈ pairPool t) :
    p.Prime ∧ q.Prime ∧ 2^(104*t) < p ∧ p ≤ 2^(120*t) ∧
    2^(136*t-8) < q ∧ p < q ∧ 2^(256*t-16) < p*q ∧ p*q ≤ 2^(256*t) := by
  obtain ⟨j,hj,hh⟩ := mem_biUnion.mp h
  have hlt := mem_range.mp hj
  obtain ⟨hp,hq⟩ := mem_product.mp hh
  obtain ⟨hpp,h1,h2⟩ := mem_bin.mp hp
  obtain ⟨hqq,h3,h4⟩ := mem_bin.mp hq
  have hx : p ≤ 2^(120*t) := h2.trans (Nat.pow_le_pow_right (by decide) (by unfold lowExp; omega))
  have hy : 2^(136*t-8) < q := lt_of_le_of_lt
    (Nat.pow_le_pow_right (by decide) (by unfold highExp; omega)) h3
  have hz : 2^(120*t) ≤ (2:ℕ)^(136*t-8) := Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨hpp,hqq,lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by unfold lowExp; omega)) h1,
    hx,hy,by omega,?_,?_⟩
  · have h' := Nat.mul_lt_mul_of_lt_of_lt h1 h3
    rwa [← pow_add,show lowExp t j + highExp t j = 256*t-16 by unfold lowExp highExp; omega] at h'
  · have h' := Nat.mul_le_mul h2 h4
    rwa [← pow_add,show lowExp t j+8+(highExp t j+8)=256*t by unfold lowExp highExp; omega] at h'

theorem small_labels {t i : ℕ} (ht : 16 ≤ t) (hi : i < (240*t)^3) :
    label i < 2^(8*t) := by
  have hu : 256*t ≤ 2^(2*t) := by
    clear hi
    induction t,ht using Nat.le_induction with
    | base => norm_num
    | succ a ha ih =>
      rw [mul_add 2 a 1,pow_add]
      omega
  have hx := (label_le (k := 240*t) (by omega) hi).trans_lt (limit (240*t) (by omega)).2.1
  have hg := Nat.pow_le_pow_left (show 240*t ≤ 2^(2*t) by omega) 4
  rw [← pow_mul,show 2*t*4=8*t by omega] at hg
  exact hx.trans_le hg

#print axioms event_count
#print axioms box_range
#print axioms small_labels
end Josephus
end

section
open Finset
namespace Josephus

theorem pool_unique {t p q r s : ℕ} (ht : 16 ≤ t)
    (hp : (p,q) ∈ pairPool t) (hr : (r,s) ∈ pairPool t)
    (he : p*q=r*s) : (p,q)=(r,s) := by
  obtain ⟨hp,hq,_,_,_,h1,_⟩ := box_range ht hp
  obtain ⟨hr,hs,_,_,_,h2,_⟩ := box_range ht hr
  have hd : p ∣ r*s := he ▸ dvd_mul_right _ _
  rcases hp.dvd_mul.mp hd with h|h
  · have ht' := (Nat.prime_dvd_prime_iff_eq hp hr).mp h
    subst r
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hp.pos he)
  have ht' := (Nat.prime_dvd_prime_iff_eq hp hs).mp h
  subst s
  rw [mul_comm r] at he
  have := Nat.eq_of_mul_eq_mul_left hp.pos he
  omega

theorem common_input {t : ℕ} (ht : 16 ≤ t) :
    ∃ n, Even n ∧ 2^(256*t-16) < n ∧ n < 2^(256*t+1) ∧
      ∃ V : Finset ℕ, 50*t^2 ≤ V.card ∧
        ∀ i ∈ V, i < (240*t)^3 ∧ ∃ p q, (p,q) ∈ pairPool t ∧ n=label i+p*q := by
  classical
  have hr (x : ℕ × ℕ × ℕ) (hx : x ∈ events t) :
      Even (eventInput x) ∧ 2^(256*t-16) < eventInput x ∧ eventInput x < 2^(256*t+1) := by
    obtain ⟨i,p,q⟩ := x
    obtain ⟨hi,hpq⟩ := mem_product.mp hx
    obtain ⟨hp,hq,hl,_,_,hl',hm,hu⟩ := box_range ht hpq
    have h0 : (2:ℕ)^2 ≤ 2^(104*t) := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 := hp.eq_two_or_odd.resolve_left (by omega)
    have h2 := hq.eq_two_or_odd.resolve_left (by omega)
    have h3 := (odd_label i).2
    have h4 : label i < 2^(8*t) := small_labels ht (mem_range.mp hi)
    have h5 : (2:ℕ)^(8*t) ≤ 2^(256*t) := Nat.pow_le_pow_right (by decide) (by omega)
    change Even (label i+p*q) ∧ 2^(256*t-16) < label i+p*q ∧ label i+p*q < 2^(256*t+1)
    rw [pow_succ (2:ℕ) (256*t)]
    refine ⟨Nat.even_iff.mpr ?_,by omega,by omega⟩
    rw [Nat.add_mod,Nat.mul_mod,h1,h2,h3]
  have hw : ∀ a ∈ events t, eventInput a ∈ range (2^(256*t+1)) :=
    fun a ha => mem_range.mpr (hr a ha).2.2
  have hc : (range (2^(256*t+1))).card * (50*t^2) ≤ (events t).card := by
    rw [card_range]
    exact event_count ht
  obtain ⟨n,_,hn⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to hw
    (nonempty_range_iff.mpr (by positivity)) hc
  let S := (events t).filter fun x => eventInput x=n
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card from lt_of_lt_of_le (by positivity) hn)
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  have h := hr x hx
  rw [he] at h
  have hi : Set.InjOn Prod.fst (↑S : Set (ℕ × ℕ × ℕ)) := by
    rintro ⟨i,p,q⟩ h1 ⟨j,r,s⟩ h2 he
    change i=j at he
    subst j
    obtain ⟨ha,hx⟩ := mem_filter.mp h1
    obtain ⟨hb,hy⟩ := mem_filter.mp h2
    have he : label i+p*q=label i+r*s := hx.trans hy.symm
    exact Prod.ext rfl (pool_unique ht (mem_product.mp ha).2 (mem_product.mp hb).2
      (Nat.add_left_cancel he))
  refine ⟨n,h.1,h.2.1,h.2.2,S.image Prod.fst,by rwa [card_image_of_injOn hi],?_⟩
  intro i hi
  obtain ⟨⟨j,p,q⟩,hh,rfl⟩ := mem_image.mp hi
  obtain ⟨ha,he⟩ := mem_filter.mp hh
  obtain ⟨hj,hp⟩ := mem_product.mp ha
  exact ⟨mem_range.mp hj,p,q,hp,he.symm⟩

#print axioms pool_unique
#print axioms common_input
end Josephus
end

section
open Finset
namespace Josephus

theorem pool_middle {t n k p : ℕ} (ht : 16 ≤ t) (hn : 2^(256*t-16) < n)
    (hk : k = Nat.log 2 n) (hu : k ≤ 256*t) (hl : 256*t-16 ≤ k) (hp : p ≤ 2^(120*t)) :
    p + width k < center n (bound k) := by
  have hx : 2^k ≤ n := by rw [hk]; exact Nat.pow_log_le_self 2 (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hn))
  have ha := (growth k (by omega)).trans hx
  have hb := (limit k (by omega)).2.1
  have hc := (center_range (show bound k < n by omega)).2
  have hd : width k ≤ 2^(120*t) := by
    unfold width
    exact (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by decide) (by omega))
  by_contra! h
  have hh : center n (bound k) ≤ 2^(120*t+1) := by rw [pow_succ]; omega
  have hi := Nat.pow_le_pow_left hh 2
  rw [← pow_mul] at hi
  have hg : (2:ℕ)^((120*t+1)*2+1) ≤ 2^(256*t-16) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_succ] at hg
  omega

theorem pool_bad {k n i p q : ℕ} (hh : Decomp n k i p q) :
    i ∈ allowed n (k^3) (preCut k) \ chosen n (k^3) := by
  obtain ⟨hi,hp,hq,hz,hpq,he⟩ := hh
  have h2 := hp.two_le
  have h0 := Nat.mul_le_mul_left p (show 1 ≤ q by omega)
  rw [mul_one] at h0
  have hdiff : n-label i=p*q := by omega
  have hnp : ¬ (n-label i).Prime := by
    rw [hdiff]
    exact Nat.not_prime_mul hp.ne_one hq.ne_one
  apply mem_sdiff.mpr
  refine ⟨mem_filter.mpr ⟨mem_range.mpr hi,?_⟩,fun h => hnp (mem_filter.mp h).2⟩
  intro r hr h
  obtain ⟨hl,hpr⟩ := Nat.mem_primesLE.mp hr
  have hd := (Nat.modEq_iff_dvd' (by omega : label i ≤ n)).mp h
  rw [hdiff] at hd
  rcases hpr.dvd_mul.mp hd with h|h
  · have := (Nat.prime_dvd_prime_iff_eq hpr hp).mp h
    omega
  · have := (Nat.prime_dvd_prime_iff_eq hpr hq).mp h
    omega

def HighRatio (t : ℕ) (U : Finset ℕ) (P Q : ℕ → ℕ) : Prop :=
  ∀ i ∈ U, label i < 2^(8*t) ∧ P i ≤ 2^(120*t) ∧ 2^(136*t-8) < Q i

theorem steep_order {t n k : ℕ} {U : Finset ℕ} {P Q : ℕ → ℕ}
    (ht : 16 ≤ t) (hk : 47 ≤ k) (hm : MarkedBy n k U P Q) (hs : HighRatio t U P Q)
    {i j l : ℕ} (hi : i ∈ U) (hj : j ∈ U) (hl : l ∈ U)
    (hij : P i < P j) (hjl : P j < P l) :
    (P j-P i)*(Q j-Q l) < (Q i-Q j)*(P l-P j) := by
  have h1 := (cross_order hk (hm i hi) (hm j hj) hij).2
  have h2 := (cross_order hk (hm j hj) (hm l hl) hjl).2
  obtain ⟨_,hp,_,hz,_,hx⟩ := hm i hi
  obtain ⟨_,hr,_,_,_,hy⟩ := hm j hj
  obtain ⟨_,hu,_,_,_,he⟩ := hm l hl
  obtain ⟨hX,hp',_⟩ := hs i hi
  obtain ⟨_,_,hq⟩ := hs j hj
  have hZ := (hs l hl).1
  have hz' : 2^2 ≤ preCut k := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    (by omega : 2 ≤ (2*(k+1)+4)/5)
  have := hp.eq_two_or_odd.resolve_left (by omega)
  have := hr.eq_two_or_odd.resolve_left (by omega)
  have := hu.eq_two_or_odd.resolve_left (by omega)
  have hscale : (2:ℕ)^(120*t)*2^(8*t)+2*2^(8*t)<4*2^(136*t-8) := by
    rw [← pow_add]
    have h3 : (2:ℕ)^(120*t+8*t) ≤ 2^(136*t-8) := Nat.pow_le_pow_right (by decide) (by omega)
    have h4 : (2:ℕ)^(8*t) ≤ 2^(136*t-8) := Nat.pow_le_pow_right (by decide) (by omega)
    have h5 : 0 < (2:ℕ)^(8*t) := by positivity
    omega
  have hgap := steep_drop (n := n) (p := P i) (q := Q j) (a := Q i-Q j) (b := P j-P i)
    (X := label i) (Y := label j) (L := 0)
    (by rwa [Nat.add_sub_of_le h1.le]) (by rwa [Nat.add_sub_of_le hij.le])
    (by omega) (Nat.zero_le _) (by omega) hp' hq.le hscale
  exact separated_slope (n := n) (X := label i) (Y := label j) (W := label j) (Z := label l)
    (p := P i) (q := Q l) (u := 0) (t := 0) (L := 0) (R := 2^(8*t))
    (by rwa [add_zero,Nat.add_sub_of_le h2.le,Nat.add_sub_of_le h1.le])
    (by rwa [add_zero,Nat.add_sub_of_le h2.le,Nat.add_sub_of_le hij.le])
    (by rwa [add_zero,Nat.add_sub_of_le h2.le,Nat.add_sub_of_le hij.le])
    (by rwa [add_zero,Nat.add_sub_of_le hij.le,Nat.add_sub_of_le hjl.le])
    (by omega) (Nat.zero_le _) (Nat.zero_le _) (by omega) (by omega)
    (hgap.trans_le (Nat.mul_le_mul_left _ (by omega : 2 ≤ P l-P j)))

/-- The arithmetic losses alone can be quadratic in the logarithmic
    block index, even in a strictly ordered region of the middle band. -/
theorem strict_crowd {t : ℕ} (ht : 16 ≤ t) :
    ∃ n k : ℕ, Even n ∧ k = Nat.log 2 n ∧ 256*t-16 ≤ k ∧ k ≤ 256*t ∧
    ∃ (V : Finset ℕ) (P Q : ℕ → ℕ),
      50*t^2 ≤ V.card ∧ V ⊆ allowed n (k^3) (preCut k) \ chosen n (k^3) ∧
      MarkedBy n k V P Q ∧
      (∀ i ∈ V, P i + width k < center n (bound k)) ∧
      ∀ i ∈ V, ∀ j ∈ V, ∀ l ∈ V, P i < P j → P j < P l →
        (P j-P i)*(Q j-Q l) < (Q i-Q j)*(P l-P j) := by
  obtain ⟨n,he,hl,hu,V,hv,hh⟩ := common_input ht
  let k := Nat.log 2 n
  have hk : 256*t-16 ≤ k := Nat.le_log_of_pow_le Nat.one_lt_two hl.le
  have hk' : k ≤ 256*t := Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hl)) hu)
  have hsize : 240*t ≤ k := by omega
  have hz : preCut k ≤ 2^(104*t) := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    (by omega : (2*(k+1)+4)/5 ≤ 104*t)
  have aux (i : ℕ) : ∃ p q, i ∈ V → (p,q) ∈ pairPool t ∧ n=label i+p*q := by
    by_cases h : i ∈ V
    · obtain ⟨p,q,hpq⟩ := (hh i h).2
      exact ⟨p,q,fun _ => hpq⟩
    · exact ⟨0,0,fun hi => False.elim (h hi)⟩
  choose P Q h using aux
  have hm : MarkedBy n k V P Q := by
    intro i hi
    obtain ⟨hp,hq,h1,_,_,h2,_⟩ := box_range ht (h i hi).1
    exact ⟨(hh i hi).1.trans_le (Nat.pow_le_pow_left hsize 3),hp,hq,hz.trans_lt h1,h2.le,(h i hi).2⟩
  have hs : HighRatio t V P Q := by
    intro i hi
    obtain ⟨_,_,_,h1,h2,_⟩ := box_range ht (h i hi).1
    exact ⟨small_labels ht (hh i hi).1,h1,h2⟩
  refine ⟨n,k,he,rfl,hk,hk',V,P,Q,hv,fun i hi => pool_bad (hm i hi),hm,?_,?_⟩
  · exact fun i hi => pool_middle ht hl rfl hk' hk (hs i hi).2.1
  · exact fun i hi j hj l hl => steep_order ht (by omega) hm hs hi hj hl

#print axioms strict_crowd
#print axioms pool_middle
#print axioms pool_bad
#print axioms steep_order
end Josephus
end

section
open Finset
namespace Josephus

def flatKey (w : ℕ × ℕ × ℕ × ℕ × ℕ) :=
  let (p,a,b,X,Y) := w
  Y + (p+b)*((p*a+X-Y)/b)

def flatInputs (t : ℕ) :=
  let T := range (2^(8*t))
  (range (2^(128*t+1)) ×ˢ (T ×ˢ (T ×ˢ (T ×ˢ T)))).image flatKey

theorem flat_count (t : ℕ) : (flatInputs t).card ≤ 2^(160*t+1) := by
  unfold flatInputs
  dsimp only
  apply card_image_le.trans
  simp only [card_product,card_range,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem block_cap {t k i : ℕ} (ht : 16 ≤ t) (hk : 18 ≤ k) (hu : k ≤ 256*t)
    (hi : i < k^3) : label i < 2^(8*t) := by
  have hh : 256*t ≤ 2^(2*t) := by
    clear hk hu hi
    induction t,ht using Nat.le_induction with
    | base => norm_num
    | succ a ha ih =>
      rw [mul_add 2 a 1,pow_add]
      omega
  have hg := Nat.pow_le_pow_left (hu.trans hh) 4
  rw [← pow_mul,show 2*t*4=8*t by omega] at hg
  exact ((label_le hk hi).trans_lt (limit k hk).2.1).trans_le hg

theorem flat_key_of_equal {n p q a b c d X Y Z H J : ℕ}
    (hx : n = X+p*(q+c+a)) (hy : n = Y+(p+b)*(q+c)) (hz : n = Z+(p+b+d)*q)
    (hX : X < H) (hY : Y < H) (hZ : Z < H) (hp : p < J)
    (_ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : a*d=b*c) :
    n ∈ (range J ×ˢ (range H ×ˢ (range H ×ˢ (range H ×ˢ range H)))).image flatKey := by
  have hlim : a*d ≤ H-1 := by
    by_contra! hg
    have hl := separated_slope (t := 0) (u := 0) (L := 0) (R := H-1)
      (p := p) (q := q) (a := a) (b := b) (c := c) (d := d)
      (n := n) (X := X) (Y := Y) (W := Y) (Z := Z)
      (by simpa using hx) (by simpa using hy) (by simpa using hy) (by simpa using hz)
      (by omega) (Nat.zero_le _) (Nat.zero_le _) (by omega) hb hg
    omega
  have h1 := Nat.le_mul_of_pos_right a hd
  have h2 := Nat.le_mul_of_pos_right b hc
  refine mem_image.mpr ⟨(p,a,b,X,Y),?_,?_⟩
  · simp only [mem_product,mem_range]
    omega
  · have hh : p*a+X=Y+b*(q+c) := by linarith
    change Y+(p+b)*((p*a+X-Y)/b)=n
    rw [hh,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ hb]
    exact hy.symm

theorem ordered_except {t k n i j l p r s q v u : ℕ}
    (ht : 16 ≤ t) (hk : 84 ≤ k) (hu : k ≤ 256*t)
    (hn : 2^k ≤ n) (hn' : n < 2^(256*t+1)) (hfree : n ∉ flatInputs t)
    (hi : Decomp n k i p q) (hj : Decomp n k j r v) (hl : Decomp n k l s u)
    (hpr : p < r) (hrs : r < s) :
    (r-p)*(v-u) < (q-v)*(s-r) := by
  apply lt_of_le_of_ne (ordered_factors_84 hk hn hi hj hl hpr hrs)
  intro he
  have h1 := (cross_order (by omega) hi hj hpr).2
  have h2 := (cross_order (by omega) hj hl hrs).2
  obtain ⟨hi,_,_,_,hp,hx⟩ := hi
  obtain ⟨hj,_,_,_,_,hy⟩ := hj
  obtain ⟨hl,_,_,_,_,hz⟩ := hl
  have h3 : p < 2^(128*t+1) := by
    by_contra! h
    have h4 := Nat.mul_le_mul h (h.trans hp)
    rw [← pow_add] at h4
    have := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
      (show 256*t+1 ≤ 128*t+1+(128*t+1) by omega)
    omega
  apply hfree
  exact flat_key_of_equal (n := n) (p := p) (q := u) (X := label i) (Y := label j) (Z := label l)
    (a := q-v) (b := r-p) (c := v-u) (d := s-r)
    (by rwa [Nat.add_sub_of_le h2.le,Nat.add_sub_of_le h1.le])
    (by rwa [Nat.add_sub_of_le hpr.le,Nat.add_sub_of_le h2.le])
    (by rwa [Nat.add_sub_of_le hpr.le,Nat.add_sub_of_le hrs.le])
    (block_cap ht (by omega) hu hi) (block_cap ht (by omega) hu hj)
    (block_cap ht (by omega) hu hl) h3 (by omega) (by omega) (by omega) (by omega) he.symm

#print axioms flat_count
#print axioms ordered_except
end Josephus
end

section
open Finset
namespace Josephus

noncomputable def fiberAt (t n : ℕ) := (events t).filter fun x => eventInput x=n
noncomputable def richInputs (t : ℕ) :=
  ((range (2^(256*t+1))).filter fun n => 50*t^2 ≤ (fiberAt t n).card) \ flatInputs t

theorem fiber_injective {t : ℕ} (ht : 16 ≤ t) (n : ℕ) :
    Set.InjOn Prod.fst (↑(fiberAt t n) : Set (ℕ × ℕ × ℕ)) := by
  rintro ⟨i,p,q⟩ h1 ⟨j,r,s⟩ h2 he
  change i=j at he
  subst j
  obtain ⟨ha,hx⟩ := mem_filter.mp h1
  obtain ⟨hb,hy⟩ := mem_filter.mp h2
  have he : label i+p*q=label i+r*s := hx.trans hy.symm
  exact Prod.ext rfl (pool_unique ht (mem_product.mp ha).2 (mem_product.mp hb).2
    (Nat.add_left_cancel he))

theorem fiber_bound {t : ℕ} (ht : 16 ≤ t) (n : ℕ) :
    (fiberAt t n).card ≤ (240*t)^3 := by
  have hs : (fiberAt t n).image Prod.fst ⊆ range ((240*t)^3) := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    exact (mem_product.mp (mem_filter.mp ha).1).1
  have hh := card_le_card hs
  rwa [Finset.card_image_of_injOn (fiber_injective ht n),card_range] at hh

theorem event_mass {t : ℕ} (ht : 16 ≤ t) :
    2^(256*t+1)*(52*t^2) ≤ (events t).card := by
  rw [events,card_product,card_range]
  have h := Nat.mul_le_mul_left ((240*t)^3) (pool_count ht)
  have h0 : 0 < t := by omega
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (2*(256*t))^2)
  rw [pow_succ (2:ℕ) (256*t)]
  linarith only [h,Nat.zero_le (2^(256*t)*t^4)]

theorem event_bounds {t : ℕ} (ht : 16 ≤ t) (x : ℕ × ℕ × ℕ) (hx : x ∈ events t) :
    Even (eventInput x) ∧ 2^(256*t-16) < eventInput x ∧ eventInput x < 2^(256*t+1) := by
  obtain ⟨i,p,q⟩ := x
  obtain ⟨hi,hpq⟩ := mem_product.mp hx
  obtain ⟨hp,hq,hl,_,_,hl',hm,hu⟩ := box_range ht hpq
  have h0 : (2:ℕ)^2 ≤ 2^(104*t) := Nat.pow_le_pow_right (by decide) (by omega)
  have h1 := hp.eq_two_or_odd.resolve_left (by omega)
  have h2 := hq.eq_two_or_odd.resolve_left (by omega)
  have h3 := (odd_label i).2
  have h4 : label i < 2^(8*t) := small_labels ht (mem_range.mp hi)
  have h5 : (2:ℕ)^(8*t) ≤ 2^(256*t) := Nat.pow_le_pow_right (by decide) (by omega)
  change Even (label i+p*q) ∧ 2^(256*t-16) < label i+p*q ∧ label i+p*q < 2^(256*t+1)
  rw [pow_succ (2:ℕ) (256*t)]
  refine ⟨Nat.even_iff.mpr ?_,by omega,by omega⟩
  rw [Nat.add_mod,Nat.mul_mod,h1,h2,h3]

theorem mass_upper {t : ℕ} (ht : 16 ≤ t) :
    (events t).card ≤ 2^(256*t+1)*(50*t^2) +
      ((richInputs t).card+(flatInputs t).card)*(240*t)^3 := by
  let N := 2^(256*t+1)
  let R := richInputs t ∪ flatInputs t
  let f := fun n => (fiberAt t n).card
  have hsum : ∑ n ∈ range N, f n = (events t).card := by
    unfold f fiberAt
    rw [sum_card_fiberwise_eq_card_filter (events t) (range N) eventInput,
      filter_true_of_mem (fun x h => mem_range.mpr (event_bounds ht x h).2.2)]
  have he := sum_filter_add_sum_filter_not (range N) (fun n => n ∈ R) f
  have h1 : (∑ n ∈ (range N).filter (fun i => i ∈ R), f n) ≤
      ((richInputs t).card+(flatInputs t).card)*(240*t)^3 := by
    have hs : (range N).filter (fun i => i ∈ R) ⊆ R := fun _ h => (mem_filter.mp h).2
    refine (sum_le_sum (s := (range N).filter (fun i => i ∈ R))
      (f := f) (g := fun _ => (240*t)^3) (fun i _ => fiber_bound ht i)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact Nat.mul_le_mul_right _ ((card_le_card hs).trans (card_union_le _ _))
  have h2 : (∑ n ∈ (range N).filter (fun i => i ∉ R), f n) ≤ N*(50*t^2) := by
    have hs (i : ℕ) (hi : i ∈ (range N).filter (fun j => j ∉ R)) : f i ≤ 50*t^2 := by
      obtain ⟨hi,hout⟩ := mem_filter.mp hi
      by_contra! hu
      apply hout
      by_cases h : i ∈ flatInputs t
      · exact mem_union_right _ h
      exact mem_union_left _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hi,hu.le⟩,h⟩)
    refine (sum_le_sum hs).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact Nat.mul_le_mul_right _ ((card_le_card (filter_subset _ _)).trans_eq (card_range N))
  exact hsum.symm.le.trans (he.symm.le.trans (by rw [add_comm]; exact Nat.add_le_add h2 h1))

theorem many_free {t : ℕ} (ht : 16 ≤ t) :
    2^(256*t+1) ≤ (richInputs t).card * (240^3*t) := by
  have hm : 240*t ≤ 2^(2*t) := by
    induction t,ht using Nat.le_induction with
    | base => norm_num
    | succ a ha ih =>
      rw [mul_add 2 a 1,pow_add]
      omega
  have hsmall : (flatInputs t).card*(240*t)^3 ≤ 2^(256*t+1) := by
    apply (Nat.mul_le_mul (flat_count t) (Nat.pow_le_pow_left hm 3)).trans
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h0 : 0 < t := by omega
  have h := (event_mass ht).trans (mass_upper ht)
  have h1 := Nat.mul_le_mul_left (2^(256*t+1)) (show 1 ≤ t^2 from Nat.pow_pos h0)
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < t^2)
  linarith only [h,hsmall,h1]

#print axioms many_free
end Josephus
end

section
open Finset
namespace Josephus

noncomputable def midBad (n k : ℕ) : Finset ℕ := by
  classical
  exact (allowed n (k^3) (preCut k) \ chosen n (k^3)).filter fun i =>
    ∃ p q, Decomp n k i p q ∧ p+width k < center n (bound k)

def NoFlat (n k : ℕ) := ∀ i j l p r s q v u : ℕ,
  Decomp n k i p q → Decomp n k j r v → Decomp n k l s u → p < r → r < s →
    (r-p)*(v-u) < (q-v)*(s-r)

theorem rich_spec {t n : ℕ} (ht : 16 ≤ t) (h : n ∈ richInputs t) :
    let k := Nat.log 2 n
    Even n ∧ 256*t-16 ≤ k ∧ k ≤ 256*t ∧
      NoFlat n k ∧ 50*t^2 ≤ (midBad n k).card := by
  classical
  intro k
  obtain ⟨hr,hfree⟩ := mem_sdiff.mp h
  obtain ⟨_,hh⟩ := mem_filter.mp hr
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (fiberAt t n).card from
    lt_of_lt_of_le (by positivity) hh)
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  have hb := event_bounds ht x hx
  rw [he] at hb
  obtain ⟨hev,hl,hu⟩ := hb
  have hk : 256*t-16 ≤ k := Nat.le_log_of_pow_le Nat.one_lt_two hl.le
  have hk' : k ≤ 256*t := Nat.le_of_lt_succ
    (Nat.log_lt_of_lt_pow (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hl)) hu)
  have hsize : 240*t ≤ k := by omega
  have hle : 2^k ≤ n := Nat.pow_log_le_self 2 (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hl))
  refine ⟨hev,hk,hk',fun _ _ _ _ _ _ _ _ _ => ordered_except ht (by omega) hk' hle hu hfree,?_⟩
  have hz : preCut k ≤ 2^(104*t) := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    (by omega : (2*(k+1)+4)/5 ≤ 104*t)
  have hsub : (fiberAt t n).image Prod.fst ⊆ midBad n k := by
    intro v hv
    obtain ⟨⟨i,p,q⟩,hi,rfl⟩ := mem_image.mp hv
    obtain ⟨hm,he⟩ := mem_filter.mp hi
    obtain ⟨hi',hpq⟩ := mem_product.mp hm
    obtain ⟨hp,hq,h1,h2,_,h3,_⟩ := box_range ht hpq
    have hd : Decomp n k i p q :=
      ⟨(mem_range.mp hi').trans_le (Nat.pow_le_pow_left hsize 3),hp,hq,hz.trans_lt h1,h3.le,he.symm⟩
    exact mem_filter.mpr ⟨pool_bad hd,p,q,hd,pool_middle ht hl rfl hk' hk h2⟩
  have hc := card_le_card hsub
  rw [Finset.card_image_of_injOn (fiber_injective ht n)] at hc
  exact hh.trans hc

/-- Many inputs in each wide block have no flat triple *anywhere*, yet
    the middle losses alone cover quadratically many legitimate seats. -/
theorem strict_mass (t : ℕ) (ht : 16 ≤ t) :
    ∃ X : Finset ℕ, 2^(256*t+1) ≤ X.card * (240^3*t) ∧
      ∀ n ∈ X, let k := Nat.log 2 n
      Even n ∧ 256*t-16 ≤ k ∧ k ≤ 256*t ∧
      NoFlat n k ∧ k^2 ≤ 1311*(midBad n k).card := by
  refine ⟨richInputs t,many_free ht,?_⟩
  intro n hn k
  obtain ⟨he,hl,hu,hs,hb⟩ := rich_spec ht hn
  refine ⟨he,hl,hu,hs,?_⟩
  have h2 := Nat.pow_le_pow_left hu 2
  unfold k
  linarith only [h2,hb,Nat.zero_le (t^2)]

#print axioms rich_spec
#print axioms strict_mass
end Josephus
end

section
open Finset
namespace Josephus

theorem keep_ledger {m : ℕ} (A V : Finset ℕ) {F : Finset ℕ} (hf : F ⊆ induced m V) :
    let G := keep m F A
    let B := V \ A
    let D := isolatedEdges m F ∩ induced m (support m F \ A)
    (F ∩ induced m A).card + B.card =
      G.card + D.card + (B \ support m G).card := by
  intro G B D
  have hs : G ⊆ F := filter_subset _ _
  have hv := support_in (hs.trans hf)
  have he : support m G \ A = B ∩ support m G := by
    ext v
    simp only [B,mem_sdiff,mem_inter]
    exact ⟨fun h => ⟨⟨hv h.1,h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩
  have hh : G.card + D.card = (F ∩ induced m A).card + (support m G \ A).card :=
    keep_exact A (hf.trans (filter_subset _ _))
  rw [he] at hh
  have he' := card_sdiff_add_card_inter B (support m G)
  omega

theorem chosen_sub {n k : ℕ} (hk : 64 ≤ k) (hn : 2^k ≤ n ∧ n < 2^(k+1)) :
    chosen n (k^3) ⊆ allowed n (k^3) (preCut k) := by
  intro i hi
  obtain ⟨hr,hp⟩ := mem_filter.mp hi
  have ha := (label_le (by omega) (mem_range.mp hr)).trans_lt (limit k (by omega)).2.1
  have h1 := (growth k (by omega)).trans hn.1
  have h2 := (range_cutoff (by omega) hn.1 hn.2).1
  have h3 := (preCut_range hk).2.2
  have h4 := hp.two_le
  refine mem_filter.mpr ⟨hr,(residue_iff (by omega) h4).mp ?_⟩
  rw [hp.minFac_eq]
  omega

/-- Quantifies the amount of discount that the incidence mask must provide
    if the retained graph is small compared with the arithmetic losses. -/
theorem rich_transfer {t n : ℕ} (ht : 16 ≤ t) (hr : n ∈ richInputs t) :
    let k := Nat.log 2 n
    let V := allowed n (k^3) (preCut k)
    let F := induced (k^3) V
    let A := chosen n (k^3)
    let G := keep (k^3) F A
    let D := isolatedEdges (k^3) F ∩ induced (k^3) (support (k^3) F \ A)
    (wins n (k^3)).card + 50*t^2 ≤
      G.card+D.card + (midBad n k \ support (k^3) G).card := by
  classical
  intro k V F A G D
  obtain ⟨_,hl,_,_,hb⟩ := rich_spec ht hr
  change 50*t^2 ≤ (midBad n k).card at hb
  have hk : 64 ≤ k := by unfold k; omega
  have hn : 2^k ≤ n ∧ n < 2^(k+1) := by
    have hn0 : n ≠ 0 := by
      intro he
      unfold k at hk
      simp [he] at hk
    exact ⟨Nat.pow_log_le_self 2 hn0,Nat.lt_pow_succ_log_self Nat.one_lt_two n⟩
  have he : G.card + D.card = (F ∩ induced (k^3) A).card + (support (k^3) G \ A).card :=
    keep_exact A (filter_subset _ _)
  have hs : induced (k^3) A ⊆ F := induced_mono _ (chosen_sub hk hn)
  rw [inter_eq_right.mpr hs] at he
  have hw : wins n (k^3) = induced (k^3) A :=
    wins_induced n ((show 2 ≤ 64^3 by decide).trans (Nat.pow_le_pow_left hk 3))
  have hx : midBad n k ∩ support (k^3) G ⊆ support (k^3) G \ A := by
    intro v hv
    obtain ⟨hm,hg⟩ := mem_inter.mp hv
    exact mem_sdiff.mpr ⟨hg,(mem_sdiff.mp (mem_filter.mp hm).1).2⟩
  have ht' := card_sdiff_add_card_inter (midBad n k) (support (k^3) G)
  have := card_le_card hx
  rw [hw]
  omega

/-- Pick entire cells of the *arithmetic* label space. Only the sum of bad
    quotas in those cells is used. The locations inside each cell are free. -/
theorem quota_cut {m n : ℕ} (hm : 2 ≤ m) {V F H : Finset ℕ}
    (hf : F ⊆ induced m V) (hh : H ⊆ chosen n m)
    (J : Finset ℕ) (cells : ℕ → Finset ℕ) (cap : ℕ → ℕ)
    (hc : ∀ i ∈ J, ((V \ chosen n m) ∩ cells i).card ≤ cap i) :
    let G := keep m F (chosen n m)
    let R := G ∩ induced m (H ∪ J.biUnion cells)
    R.card ≤ (wins n m).card + ∑ i ∈ J, cap i := by
  intro G R
  have hg : G ⊆ F := filter_subset _ _
  have hr : R ⊆ G := inter_subset_left
  have ha := support_in ((hr.trans hg).trans hf)
  have hu : support m R ⊆ H ∪ J.biUnion cells := support_in inter_subset_right
  have hsub : support m R \ chosen n m ⊆ J.biUnion (fun i => (V \ chosen n m) ∩ cells i) := by
    intro v hv
    obtain ⟨hv,hbad⟩ := mem_sdiff.mp hv
    have h := (mem_union.mp (hu hv)).resolve_left (fun hx => hbad (hh hx))
    obtain ⟨i,hi,hc⟩ := mem_biUnion.mp h
    exact mem_biUnion.mpr ⟨i,hi,mem_inter.mpr ⟨mem_sdiff.mpr ⟨ha hv,hbad⟩,hc⟩⟩
  have hcost := (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum hc))
  have hleaf (v : ℕ) (hv : v ∈ support m R \ chosen n m) : degree m R v ≤ 1 := by
    have hsm : support m R ⊆ support m G :=
      union_subset_union (image_mono _ hr) (image_mono _ hr)
    have hx := keep_leaf m F (chosen n m) v (sdiff_subset_sdiff hsm Subset.rfl hv)
    exact (Nat.add_le_add (card_le_card (filter_subset_filter _ hr))
      (card_le_card (filter_subset_filter _ hr))).trans hx
  have he := leaf_rebate (chosen n m) (((hr.trans hg).trans hf).trans (filter_subset _ _)) hleaf
  dsimp only at he
  have hW : (R ∩ induced m (chosen n m)).card ≤ (wins n m).card := by
    rw [wins_induced n hm]
    exact card_le_card inter_subset_right
  omega

#print axioms keep_ledger
#print axioms rich_transfer
#print axioms quota_cut
end Josephus
end

section
open Finset
namespace Josephus

/-- A packing certifies an upper bound for *every* single cut with these
    quotas. The assignment to a necessary cell may depend on the step. -/
theorem quota_dual {G M : Finset ℕ} {R : Finset ℕ → Finset ℕ}
    (hsub : ∀ J, R J ⊆ G) (cap f : ℕ → ℕ)
    (hh : ∀ c ∈ M, ∀ J, c ∈ R J → f c ∈ J)
    (hc : ∀ i, (M.filter (fun c => f c = i)).card ≤ cap i)
    (J : Finset ℕ) :
    (R J).card ≤ (G \ M).card + ∑ i ∈ J, cap i := by
  have hu : R J ∩ M ⊆ M.filter (fun c => f c ∈ J) := by
    intro c h
    obtain ⟨hr,hm⟩ := mem_inter.mp h
    exact mem_filter.mpr ⟨hm,hh c hm J hr⟩
  have h1 := card_le_card hu
  rw [← sum_card_fiberwise_eq_card_filter M J f] at h1
  have h2 := h1.trans (sum_le_sum (s := J) fun i _ => hc i)
  have h3 := card_le_card (sdiff_subset_sdiff (hsub J) (Subset.rfl : M ⊆ M))
  rw [← card_sdiff_add_card_inter (R J) M]
  exact Nat.add_le_add h3 h2

theorem inactive_floor {t n : ℕ} (ht : 16 ≤ t) (hr : n ∈ richInputs t) :
    let k := Nat.log 2 n
    let V := allowed n (k^3) (preCut k)
    let F := induced (k^3) V
    let A := chosen n (k^3)
    let G := keep (k^3) F A
    let D := isolatedEdges (k^3) F ∩ induced (k^3) (support (k^3) F \ A)
    G.card + D.card ≤ 24*t^2 →
    (wins n (k^3)).card + 26*t^2 ≤ (midBad n k \ support (k^3) G).card := by
  intro k V F A G D hg
  have he : (wins n (k^3)).card + 50*t^2 ≤
      G.card+D.card + (midBad n k \ support (k^3) G).card := rich_transfer ht hr
  omega

#print axioms quota_dual
#print axioms inactive_floor
end Josephus
end

section
open Finset
namespace Josephus

def price (m : ℕ) (F C : Finset ℕ) (b h : ℕ) :=
  b*h + ∑ v ∈ C, (degree m F v - h)

theorem price_bound {m b : ℕ} {R F C B : Finset ℕ} (hr : R ⊆ F)
    (hb : B ⊆ C) (hc : B.card ≤ b) (h : ℕ) :
    ∑ v ∈ B, degree m R v ≤ price m F C b h := by
  calc
    _ ≤ ∑ v ∈ B, (h + (degree m F v - h)) := by
      apply sum_le_sum
      intro v _
      have hh : degree m R v ≤ degree m F v :=
        Nat.add_le_add (card_le_card (filter_subset_filter _ hr))
          (card_le_card (filter_subset_filter _ hr))
      omega
    _ ≤ price m F C b h := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,price]
      exact Nat.add_le_add (Nat.mul_le_mul_right h hc)
        (sum_le_sum_of_subset_of_nonneg hb fun _ _ _ => Nat.zero_le _)

/-- Only the pre-sieve graph, grouped residue counts and degree thresholds.
    No individual hub needs to be declared prime. -/
theorem residue_cut {n m z y : ℕ} (hn : 262144 ≤ n)
    (hm : m = (Nat.log 2 n)^3) (hy : n ≤ y^2)
    (F J : Finset ℕ) (cells : ℕ → Finset ℕ) (b h : ℕ → ℕ)
    (hd : (↑J : Set ℕ).PairwiseDisjoint cells)
    (hv : ∀ i ∈ J, cells i ⊆ allowed n m z)
    (hc : ∀ i ∈ J, toll n z y (cells i) ≤ b i) :
    let R := F ∩ induced m (J.biUnion cells)
    R.card ≤ (wins n m).card + ∑ i ∈ J, price m F (cells i) (b i) (h i) := by
  intro R
  let A := chosen n m
  let D := fun i => cells i \ A
  have hh : (J.biUnion cells) \ A = J.biUnion D := by
    ext v
    simp only [mem_sdiff,mem_biUnion,D]
    grind
  have hd' : (↑J : Set ℕ).PairwiseDisjoint D := by
    intro i hi j hj hne
    exact (hd hi hj hne).mono sdiff_subset sdiff_subset
  have hu := incidence_bound R (J.biUnion cells) A inter_subset_right
  rw [hh,sum_biUnion hd'] at hu
  have hm' : 2 ≤ m := by
    have hx := Nat.le_log_of_pow_le Nat.one_lt_two (show 2^18 ≤ n from hn)
    exact (show 2 ≤ 18^3 by decide).trans ((Nat.pow_le_pow_left hx 3).trans_eq hm.symm)
  rw [wins_induced n hm']
  refine hu.trans (Nat.add_le_add (card_le_card inter_subset_right) (sum_le_sum ?_))
  intro i hi
  exact price_bound (R := R) (B := D i) inter_subset_left sdiff_subset
    ((vertex_toll hn hm hy (hv i hi)).trans (hc i hi)) (h i)

#print axioms price_bound
#print axioms residue_cut
end Josephus
end

section
open Finset
namespace Josephus

/-- Charge failed steps to distinct leaves. The choice is arbitrary, including
    on edges that failed at both ends. -/
theorem charge_inj {m : ℕ} {F A M : Finset ℕ} (hf : F ⊆ Icc 1 m)
    (hm : M ⊆ keep m F A) (f : ℕ → ℕ)
    (hx : ∀ c ∈ M, f c ∉ A ∧ (f c = pos c 0 m ∨ f c = pos c 1 m)) :
    Set.InjOn f (↑M : Set ℕ) := by
  let D := M.image f
  let U := support m M
  have hsub : U ⊆ support m (keep m F A) :=
    union_subset_union (image_mono _ hm) (image_mono _ hm)
  have he : M ∩ induced m (U \ D) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro c hc
    obtain ⟨hc,he⟩ := mem_inter.mp hc
    obtain ⟨_,h1,h2⟩ := mem_filter.mp he
    rcases (hx c hc).2 with h|h
    · exact (mem_sdiff.mp h1).2 (mem_image.mpr ⟨c,hc,h⟩)
    · exact (mem_sdiff.mp h2).2 (mem_image.mpr ⟨c,hc,h⟩)
  have hs : U \ (U \ D) ⊆ D := by
    intro v h
    obtain ⟨hu,hn⟩ := mem_sdiff.mp h
    exact by_contra fun hd => hn (mem_sdiff.mpr ⟨hu,hd⟩)
  have hl : ∀ v ∈ U \ (U \ D), degree m M v ≤ 1 := by
    intro v hv
    obtain ⟨c,hc,h⟩ := mem_image.mp (hs hv)
    have ha : v ∉ A := h ▸ (hx c hc).1
    have hh := keep_leaf m F A v (mem_sdiff.mpr ⟨hsub (mem_sdiff.mp hv).1,ha⟩)
    exact (Nat.add_le_add (card_le_card (filter_subset_filter _ hm))
      (card_le_card (filter_subset_filter _ hm))).trans hh
  have hb := leaf_rebate (U \ D) (hm.trans ((filter_subset _ _).trans hf)) hl
  dsimp only at hb
  rw [he,card_empty,zero_add] at hb
  apply card_image_iff.mp
  exact le_antisymm card_image_le ((Nat.le_add_right _ _).trans (hb.le.trans (card_le_card hs)))

/-- For a reference mask B₀ the number of charged leaves outside B₀ is an
    explicit extra term. Cell prices can depend on the reference, not the charges. -/
theorem potential {m : ℕ} {F A M B B₀ : Finset ℕ} (hf : F ⊆ Icc 1 m)
    (hm : M ⊆ keep m F A) (f : ℕ → ℕ)
    (hx : ∀ c ∈ M, f c ∈ B ∧ f c ∉ A ∧ (f c = pos c 0 m ∨ f c = pos c 1 m))
    (a b : ℕ → ℕ) (l : ℕ)
    (hp : ∀ c ∈ M, l ≤ a (f c) + b c + (if f c ∈ B₀ then 0 else 1)) :
    M.card*l ≤ (∑ v ∈ B, a v) + (∑ c ∈ keep m F A, b c) + (B \ B₀).card := by
  have hi := charge_inj hf hm f (fun c hc => (hx c hc).2)
  have hs : M.image f ⊆ B := by
    intro v hv
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hv
    exact (hx c hc).1
  have h1 : (∑ c ∈ M, a (f c)) ≤ ∑ v ∈ B, a v := by
    rw [← sum_image hi]
    exact sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _)
  have h2 : (∑ c ∈ M, (if f c ∈ B₀ then 0 else 1 : ℕ)) ≤ (B \ B₀).card := by
    have h : (∑ v ∈ M.image f, (if v ∈ B₀ then 0 else 1 : ℕ)) ≤
        ∑ v ∈ B, (if v ∈ B₀ then 0 else 1 : ℕ) :=
      sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _)
    rw [sum_image hi] at h
    refine h.trans ?_
    simp only [← ite_not (Membership.mem B₀ _),← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact card_le_card (fun v hv => mem_sdiff.mpr (mem_filter.mp hv))
  have h3 := sum_le_sum hp
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,sum_add_distrib] at h3
  exact h3.trans (Nat.add_le_add (Nat.add_le_add h1
    (sum_le_sum_of_subset_of_nonneg hm fun _ _ _ => Nat.zero_le _)) h2)

#print axioms charge_inj
#print axioms potential
end Josephus
end

section
open Finset
namespace Josephus

/-- Pay for deviations from an arbitrary reference mask; all candidate
    endpoints in the retained graph can be priced before assigning any loss. -/
theorem robust {m : ℕ} {F A B B₀ : Finset ℕ} (hf : F ⊆ Icc 1 m)
    (hb : support m (keep m F A) \ A ⊆ B)
    (a b : ℕ → ℕ) (l : ℕ)
    (hp : ∀ c ∈ keep m F A, ∀ v, v ∉ A → (v = pos c 0 m ∨ v = pos c 1 m) →
      l ≤ a v + b c + (if v ∈ B₀ then 0 else 1)) :
    let G := keep m F A
    G.card*l ≤ (F ∩ induced m A).card*l +
      ((∑ v ∈ B, a v) + (∑ c ∈ G, b c) + (B \ B₀).card) := by
  intro G
  let M := G \ induced m A
  let f := fun c => if pos c 0 m ∈ A then pos c 1 m else pos c 0 m
  have hs : G ⊆ F := filter_subset _ _
  have hx : ∀ c ∈ M, f c ∈ B ∧ f c ∉ A ∧ (f c = pos c 0 m ∨ f c = pos c 1 m) := by
    intro c hc
    obtain ⟨hc,hbad⟩ := mem_sdiff.mp hc
    by_cases h : pos c 0 m ∈ A
    · have ht : pos c 1 m ∉ A := fun ha => hbad (mem_filter.mpr ⟨hf (hs hc),h,ha⟩)
      have hu : pos c 1 m ∈ support m G := mem_union_right _ (mem_image.mpr ⟨c,hc,rfl⟩)
      rw [show f c = pos c 1 m from ite_eq_left h]
      exact ⟨hb (mem_sdiff.mpr ⟨hu,ht⟩),ht,Or.inr rfl⟩
    · have hu : pos c 0 m ∈ support m G := mem_union_left _ (mem_image.mpr ⟨c,hc,rfl⟩)
      rw [show f c = pos c 0 m from ite_eq_right h]
      exact ⟨hb (mem_sdiff.mpr ⟨hu,h⟩),h,Or.inl rfl⟩
  have h1 := potential (B₀ := B₀) (M := M) hf sdiff_subset f hx a b l
    (fun c hc => hp c (mem_sdiff.mp hc).1 (f c) (hx c hc).2.1 (hx c hc).2.2)
  have h2 : M.card + (F ∩ induced m A).card = G.card := by
    rw [← keep_good m F A]
    exact card_sdiff_add_card_inter G (induced m A)
  rw [← h2,add_mul,add_comm]
  exact Nat.add_le_add_left h1 _

#print axioms robust
end Josephus
end
end

section
open Finset
namespace Josephus

def factorsIn (z y x : ℕ) := (medium z y).filter (fun p => p ∣ x)

theorem gcd_factor_set (z y x : ℕ) :
    Nat.gcd (∏ p ∈ medium z y, p) x = ∏ p ∈ factorsIn z y x, p := by
  have h := prod_filter_mul_prod_filter_not (medium z y) (fun p => p ∣ x) id
  simp only [id_eq] at h
  rw [← h,mul_comm]
  apply Nat.gcd_mul_of_coprime_of_dvd
  · apply Nat.Coprime.prod_left
    intro p hp
    obtain ⟨hp,hd⟩ := mem_filter.mp hp
    exact (mem_filter.mp hp).2.coprime_iff_not_dvd.mpr hd
  · exact prod_primes_dvd x (fun _ h => Nat.prime_iff.mp
      (mem_filter.mp (mem_filter.mp h).1).2) (fun _ h => (mem_filter.mp h).2)

noncomputable def seatProd (n : ℕ) (C : Finset ℕ) := ∏ i ∈ C, (n - label i)

theorem find_divisor {n p : ℕ} {C : Finset ℕ} (hp : p.Prime) :
    p ∣ seatProd n C ↔ ∃ i ∈ C, p ∣ n - label i := by
  constructor
  · intro h
    by_contra! hh
    have hc : p.Coprime (seatProd n C) :=
      Nat.Coprime.prod_right fun i hi => hp.coprime_iff_not_dvd.mpr (hh i hi)
    exact hp.coprime_iff_not_dvd.mp hc h
  · rintro ⟨i,hi,hp⟩
    exact hp.trans (dvd_prod_of_mem (fun j => n-label j) hi)

#print axioms gcd_factor_set
#print axioms find_divisor
end Josephus
end

section
open Finset
namespace Josephus

theorem bulk_card {n k y : ℕ} {C : Finset ℕ}
    (hk : 47 ≤ k) (hn : 2^k ≤ n ∧ n < 2^(k+1))
    (hc : C ⊆ allowed n (k^3) (preCut k))
    (hy : n < (y+1)^2) (hy2 : 2 ≤ y)
    (hs : ∀ i ∈ C, y*(y-1) < n-label i) :
    (factorsIn (preCut k) y (seatProd n C)).card = (C \ chosen n (k^3)).card := by
  let B := C \ chosen n (k^3)
  obtain ⟨P,Q,hm⟩ := choose_marks hk hn (sdiff_subset_sdiff hc
    (Subset.rfl : chosen n (k^3) ⊆ chosen n (k^3)))
  have he : factorsIn (preCut k) y (seatProd n C) = B.image P := by
    ext p
    constructor
    · intro hp
      obtain ⟨hp,hd⟩ := mem_filter.mp hp
      obtain ⟨hpy,hprime⟩ := mem_filter.mp hp
      have hle := (mem_Ioc.mp hpy).2
      obtain ⟨i,hi,hd⟩ := (find_divisor hprime).mp hd
      have hiB : i ∈ B := by
        refine mem_sdiff.mpr ⟨hi,fun h => ?_⟩
        have hx := ((mem_filter.mp h).2.dvd_iff_eq hprime.ne_one).mp hd
        have hh := hs i hi
        have h1 := Nat.mul_le_mul_left y (show 1 ≤ y-1 by omega)
        rw [mul_one] at h1
        omega
      obtain ⟨_,hp',hq,_,hle',hx⟩ := hm i hiB
      refine mem_image.mpr ⟨i,hiB,?_⟩
      have hd' : n-label i = P i*Q i := by omega
      rw [hd'] at hd
      rcases hprime.dvd_mul.mp hd with hp1|hp2
      · exact (hp'.dvd_iff_eq hprime.ne_one).mp hp1
      · have he := (hq.dvd_iff_eq hprime.ne_one).mp hp2
        by_contra hne
        have hl := Nat.mul_le_mul (show P i ≤ y-1 by omega) (show Q i ≤ y by omega)
        rw [mul_comm (y-1)] at hl
        have hh := hs i hi
        omega
    · intro hp
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
      obtain ⟨_,hp,hq,hz,hpq,he⟩ := hm i hi
      have hle : P i ≤ y := by
        by_contra! hu
        have ht := Nat.mul_le_mul (show y+1 ≤ P i by omega) (show y+1 ≤ Q i by omega)
        rw [sq] at hy
        omega
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hz,hle⟩,hp⟩,
        (find_divisor hp).mpr ⟨i,(mem_sdiff.mp hi).1,?_⟩⟩
      exact ⟨Q i,by omega⟩
  rw [he,card_image_of_injOn (primes_injective hk hm).1]

noncomputable def bulkValue (n z y : ℕ) (C : Finset ℕ) :=
  Nat.gcd (∏ p ∈ medium z y, p) (seatProd n C)

theorem bulk_window {n k y : ℕ} {C : Finset ℕ}
    (hk : 47 ≤ k) (hn : 2^k ≤ n ∧ n < 2^(k+1))
    (hc : C ⊆ allowed n (k^3) (preCut k))
    (hy : n < (y+1)^2) (hy2 : 2 ≤ y)
    (hs : ∀ i ∈ C, y*(y-1) < n-label i) :
    let b := (C \ chosen n (k^3)).card
    (preCut k+1)^b ≤ bulkValue n (preCut k) y C ∧ bulkValue n (preCut k) y C ≤ y^b := by
  dsimp only [bulkValue]
  rw [gcd_factor_set,← bulk_card hk hn hc hy hy2 hs]
  constructor
  · rw [← prod_const]
    exact prod_le_prod fun _ hp => (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
  · rw [← prod_const]
    exact prod_le_prod fun _ hp => (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hp).1).1).2

#print axioms bulk_card
#print axioms bulk_window
end Josephus
end

section
open Finset
namespace Josephus

/-- A lower quota in C consumes part of the upper quota in R even if the
    location of the hits is unknown on each side. -/
theorem shared_cap {P R C : Finset ℕ} {u l : ℕ}
    (hu : (R \ P).card ≤ u) (hl : l ≤ (C \ P).card) :
    ((R \ C) \ P).card + l ≤ u + (C \ R).card := by
  let X := (R \ C) \ P
  let Y := (C ∩ R) \ P
  have hs : X ∪ Y ⊆ R \ P := by
    intro i hi
    rcases mem_union.mp hi with h|h
    · exact mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp h).1).1,(mem_sdiff.mp h).2⟩
    · exact mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp h).1).2,(mem_sdiff.mp h).2⟩
  have hd : Disjoint X Y := by
    apply disjoint_left.mpr
    intro i hi hj
    exact (mem_sdiff.mp (mem_sdiff.mp hi).1).2 (mem_inter.mp (mem_sdiff.mp hj).1).1
  have he : C \ P ⊆ Y ∪ (C \ R) := by
    intro i hi
    obtain ⟨hc,hp⟩ := mem_sdiff.mp hi
    by_cases hr : i ∈ R
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hc,hr⟩,hp⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hc,hr⟩)
  have h1 := (card_le_card hs).trans hu
  rw [card_union_of_disjoint hd] at h1
  have h2 := hl.trans ((card_le_card he).trans (card_union_le _ _))
  change X.card + l ≤ _
  omega

theorem shared_clear {P R C : Finset ℕ} {u l : ℕ}
    (hu : (R \ P).card ≤ u) (hl : l ≤ (C \ P).card)
    (hs : u + (C \ R).card ≤ l) :
    R \ C ⊆ P := by
  have h := (shared_cap hu hl).trans hs
  exact sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))

theorem shared_steps {n m : ℕ} (hm : 2 ≤ m) (J : Finset ℕ)
    (R C : ℕ → Finset ℕ) (u l : ℕ → ℕ)
    (hu : ∀ j ∈ J, (R j \ chosen n m).card ≤ u j)
    (hl : ∀ j ∈ J, l j ≤ (C j \ chosen n m).card)
    (hs : ∀ j ∈ J, u j + (C j \ R j).card ≤ l j) :
    let T := J.biUnion fun j => R j \ C j
    (induced m T).card ≤ (wins n m).card := by
  intro T
  rw [wins_induced n hm]
  apply card_le_card
  apply induced_mono
  intro i hi
  obtain ⟨j,hj,hij⟩ := mem_biUnion.mp hi
  exact shared_clear (hu j hj) (hl j hj) (hs j hj) hij

#print axioms shared_cap
#print axioms shared_clear
#print axioms shared_steps
end Josephus
end

section
open Finset
namespace Josephus

theorem group_root {k n : ℕ} (hk : 47 ≤ k) (hn : 2^k ≤ n ∧ n < 2^(k+1)) :
    let y := Nat.sqrt n
    n < (y+1)^2 ∧ 2 ≤ y ∧ y < (preCut k+1)^2 ∧
    ∀ i < k^3, y*(y-1) < n-label i := by
  intro y
  have hy : y^2 ≤ n := by rw [sq]; exact Nat.sqrt_le n
  have hu : n < (y+1)^2 := by rw [sq]; exact Nat.lt_succ_sqrt n
  have h0 : 0 < preCut k := by unfold preCut; positivity
  have hz : 2*preCut k < y := by
    have h : (2*(2*preCut k))^2 ≤ n := by
      apply le_trans _ hn.1
      unfold preCut
      rw [← pow_succ' (2 : ℕ), ← pow_succ' (2 : ℕ), ← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    by_contra! hh
    have ht := Nat.pow_le_pow_left (show y+1 ≤ 2*(2*preCut k) by omega) 2
    omega
  have hl : y < (preCut k+1)^2 := by
    have h : 2^(k+1) ≤ (preCut k ^ 2)^2 := by
      unfold preCut
      rw [← pow_mul,← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    by_contra! hh
    have ht := Nat.pow_le_pow_left ((Nat.pow_le_pow_left
      (show preCut k ≤ preCut k+1 by omega) 2).trans hh) 2
    omega
  refine ⟨hu,by omega,hl,?_⟩
  intro i hi
  have hh := seat_cap_47 hk hi
  have hy' := Nat.pow_le_pow_right (show 0 < y by omega) (by decide : 1 ≤ 2)
  rw [pow_one] at hy'
  rw [Nat.mul_sub,mul_one,← sq]
  omega

noncomputable def groupCode (n k : ℕ) (C : Finset ℕ) :=
  let d := bulkValue n (preCut k) (Nat.sqrt n) C
  if d = 1 then 0 else if d ≤ Nat.sqrt n then 1 else 2

theorem group_code {k n : ℕ} {C : Finset ℕ}
    (hk : 47 ≤ k) (hn : 2^k ≤ n ∧ n < 2^(k+1))
    (hc : C ⊆ allowed n (k^3) (preCut k)) :
    groupCode n k C = min 2 (C \ chosen n (k^3)).card := by
  obtain ⟨hy,hy2,hl,hs⟩ := group_root hk hn
  obtain ⟨h1,h2⟩ := bulk_window hk hn hc hy hy2
    (fun i hi => hs i (mem_range.mp (mem_filter.mp (hc hi)).1))
  have h0 : 0 < preCut k := by unfold preCut; positivity
  unfold groupCode
  dsimp only
  generalize (C \ chosen n (k^3)).card = b at *
  rcases b with _|(_|b)
  · rw [pow_zero] at h1 h2
    split <;> omega
  · rw [pow_one] at h1 h2
    split <;> omega
  · have hh := Nat.pow_le_pow_right (show 0 < preCut k+1 by omega)
      (show 2 ≤ b+1+1 by omega)
    split
    · omega
    split <;> omega

#print axioms group_root
#print axioms group_code
end Josephus
end

section
open Finset
namespace Josephus

/-- A single integer for the whole set. The power retains repeated factors in
    distinct seats and avoids any single-hit assumption on the prime range. -/
noncomputable def batch (n w : ℕ) (C : Finset ℕ) :=
  Nat.gcd ((∏ p ∈ medium w (Nat.sqrt n), p)^C.card) (seatProd n C)

theorem batch_lower {n m w : ℕ} {C : Finset ℕ}
    (hc : C ⊆ allowed n m w) (hs : ∀ i ∈ C, 2 ≤ n-label i) :
    (w+1)^(C \ chosen n m).card ≤ batch n w C := by
  let B := C \ chosen n m
  let f := fun i => (n - label i).minFac
  let M := ∏ p ∈ medium w (Nat.sqrt n), p
  have hf (i : ℕ) (hi : i ∈ B) : f i ∈ medium w (Nat.sqrt n) := by
    obtain ⟨hi,hx⟩ := mem_sdiff.mp hi
    have h2 := hs i hi
    obtain ⟨hr,ha⟩ := mem_filter.mp (hc hi)
    have hp : ¬ (n-label i).Prime := fun hp => hx (mem_filter.mpr ⟨hr,hp⟩)
    have hl : w < f i := (residue_iff (by omega) h2).mpr ha
    have hu : f i ^2 ≤ n := (Nat.minFac_sq_le_self (by omega) hp).trans (Nat.sub_le _ _)
    rw [sq] at hu
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl,Nat.le_sqrt.mpr hu⟩,Nat.minFac_prime (by omega)⟩
  have hm : (∏ i ∈ B, f i) ∣ M^C.card := by
    have h : (∏ i ∈ B, f i) ∣ ∏ _i ∈ B, M :=
      prod_dvd_prod_of_dvd _ _ fun i hi => dvd_prod_of_mem id (hf i hi)
    rw [prod_const] at h
    exact h.trans (pow_dvd_pow M (card_le_card sdiff_subset))
  have he : (∏ i ∈ B, f i) ∣ seatProd n C := by
    have h : (∏ i ∈ B, f i) ∣ seatProd n B :=
      prod_dvd_prod_of_dvd f (fun i => n-label i) (fun i _ => Nat.minFac_dvd _)
    exact h.trans (prod_dvd_prod_of_subset B C _ sdiff_subset)
  have hg : (∏ i ∈ B, f i) ∣ batch n w C := Nat.dvd_gcd hm he
  have hp : 0 < seatProd n C := prod_pos (fun i hi => lt_of_lt_of_le (by decide) (hs i hi))
  have hb : 0 < batch n w C := Nat.gcd_pos_of_pos_right _ hp
  refine le_trans ?_ (Nat.le_of_dvd hb hg)
  rw [← prod_const]
  exact prod_le_prod (fun i hi => (mem_Ioc.mp (mem_filter.mp (hf i hi)).1).1)

theorem batch_certificate {n m w r : ℕ} {C F : Finset ℕ}
    (hm : 2 ≤ m) (hf : F ⊆ Icc 1 m)
    (hsub : support m F ⊆ C) (hc : C ⊆ allowed n m w)
    (hs : ∀ i ∈ C, 2 ≤ n-label i)
    (hr : r+F.card ≤ (support m F).card)
    (ht : batch n w C < (w+1)^((support m F).card-F.card-r+1)) :
    r ≤ (wins n m).card := by
  have hl := (batch_lower hc hs).trans_lt ht
  have he : (C \ chosen n m).card < (support m F).card-F.card-r+1 := by
    by_contra! h
    exact (not_lt_of_ge (Nat.pow_le_pow_right (by omega : 0 < w+1) h)) hl
  have hu := card_le_card (sdiff_subset_sdiff hsub (Subset.rfl : chosen n m ⊆ chosen n m))
  have h := support_bound hf (chosen n m)
  rw [wins_induced n hm]
  omega

#print axioms batch_lower
#print axioms batch_certificate
end Josephus
end

section
open Finset
namespace Josephus

noncomputable def improve (n k : ℕ) (T : Finset (Finset ℕ)) (S : Finset ℕ × Finset ℕ) :=
  (S.1 ∪ ((T.filter fun C => groupCode n k C < 2 ∧ groupCode n k C ≤ (C ∩ S.2).card).biUnion
    fun C => C \ S.2),
   S.2 ∪ ((T.filter fun C => (C \ S.1).card ≤ groupCode n k C).biUnion fun C => C \ S.1))

noncomputable def rounds (n k : ℕ) (T : Finset (Finset ℕ)) : ℕ → Finset ℕ × Finset ℕ
  | 0 => (∅, ∅)
  | r+1 => improve n k T (rounds n k T r)

theorem infer_marks {n k : ℕ} {T : Finset (Finset ℕ)}
    (hk : 47 ≤ k) (hn : 2^k ≤ n ∧ n < 2^(k+1))
    (hc : ∀ C ∈ T, C ⊆ allowed n (k^3) (preCut k)) (r : ℕ) :
    (rounds n k T r).1 ⊆ chosen n (k^3) ∧
    Disjoint (rounds n k T r).2 (chosen n (k^3)) := by
  induction r with
  | zero => simp [rounds]
  | succ r ih =>
    let P := chosen n (k^3)
    let A := (rounds n k T r).1
    let B := (rounds n k T r).2
    rw [rounds]
    constructor
    · intro i hi
      rcases mem_union.mp hi with h|h
      · exact ih.1 h
      obtain ⟨C,hC,hi⟩ := mem_biUnion.mp h
      obtain ⟨hc',hl,hu⟩ := mem_filter.mp hC
      have hcode := group_code hk hn (hc C hc')
      have hsub : C ∩ B ⊆ C \ P := by
        intro v hv
        obtain ⟨hx,hb⟩ := mem_inter.mp hv
        exact mem_sdiff.mpr ⟨hx,disjoint_left.mp ih.2 hb⟩
      have he : C ∩ B = C \ P := by
        apply eq_of_subset_of_card_le hsub
        unfold P B
        omega
      by_contra hn'
      have hx : i ∈ C \ P := mem_sdiff.mpr ⟨(mem_sdiff.mp hi).1,hn'⟩
      rw [← he] at hx
      exact (mem_sdiff.mp hi).2 (mem_inter.mp hx).2
    · apply disjoint_left.mpr
      intro i hi hp
      rcases mem_union.mp hi with h|h
      · exact disjoint_left.mp ih.2 h hp
      obtain ⟨C,hC,hi⟩ := mem_biUnion.mp h
      obtain ⟨hc',hl⟩ := mem_filter.mp hC
      have hcode := group_code hk hn (hc C hc')
      have he : C \ P = C \ A := by
        apply eq_of_subset_of_card_le (sdiff_subset_sdiff Subset.rfl ih.1)
        omega
      have hx : i ∈ C \ A := hi
      rw [← he] at hx
      exact (mem_sdiff.mp hx).2 hp

theorem grid_steps {n k : ℕ} {T : Finset (Finset ℕ)}
    (hk : 47 ≤ k) (hn : 2^k ≤ n ∧ n < 2^(k+1))
    (hc : ∀ C ∈ T, C ⊆ allowed n (k^3) (preCut k)) (r : ℕ) :
    (induced (k^3) (rounds n k T r).1).card ≤ (wins n (k^3)).card := by
  rw [wins_induced n ((show 2 ≤ 47^3 by decide).trans (Nat.pow_le_pow_left hk 3))]
  exact card_le_card (induced_mono _ (infer_marks hk hn hc r).1)

#print axioms infer_marks
#print axioms grid_steps
end Josephus
end

section
open Finset
namespace Josephus

noncomputable def band (n a b : ℕ) (C : Finset ℕ) :=
  Nat.gcd ((∏ p ∈ medium a b, p)^C.card) (seatProd n C)

theorem band_count {n a b d : ℕ} {C : Finset ℕ} (hs : ∀ i ∈ C, 2 ≤ n-label i)
    (ht : band n a b C < (a+1)^(d+1)) :
    (C.filter (fun i => (n-label i).minFac ∈ medium a b)).card ≤ d := by
  let B := C.filter (fun i => (n-label i).minFac ∈ medium a b)
  let f := fun i => (n-label i).minFac
  let M := ∏ p ∈ medium a b, p
  have hf (i : ℕ) (hi : i ∈ B) : f i ∈ medium a b := (mem_filter.mp hi).2
  have hm : (∏ i ∈ B, f i) ∣ M^C.card := by
    have h : (∏ i ∈ B, f i) ∣ ∏ _i ∈ B, M :=
      prod_dvd_prod_of_dvd _ _ fun i hi => dvd_prod_of_mem id (hf i hi)
    rw [prod_const] at h
    exact h.trans (pow_dvd_pow M (card_le_card (filter_subset _ _)))
  have he : (∏ i ∈ B, f i) ∣ seatProd n C := by
    have h : (∏ i ∈ B, f i) ∣ seatProd n B :=
      prod_dvd_prod_of_dvd f (fun i => n-label i) (fun i _ => Nat.minFac_dvd _)
    exact h.trans (prod_dvd_prod_of_subset B C _ (filter_subset _ _))
  have hg : (∏ i ∈ B, f i) ∣ band n a b C := Nat.dvd_gcd hm he
  have hp : 0 < seatProd n C := prod_pos (fun i hi => lt_of_lt_of_le (by decide) (hs i hi))
  have hb : 0 < band n a b C := Nat.gcd_pos_of_pos_right _ hp
  have hlow : (a+1)^B.card ≤ ∏ i ∈ B, f i := by
    rw [← prod_const]
    exact prod_le_prod (fun i hi => (mem_Ioc.mp (mem_filter.mp (hf i hi)).1).1)
  by_contra! h
  exact (not_lt_of_ge ((Nat.pow_le_pow_right (show 0 < a+1 by omega) h).trans
    (hlow.trans (Nat.le_of_dvd hb hg)))) ht

theorem band_steps {n m w : ℕ} {C F : Finset ℕ}
    (hm : 2 ≤ m) (hf : F ⊆ Icc 1 m)
    (hsub : support m F ⊆ C) (hc : C ⊆ allowed n m w)
    (hs : ∀ i ∈ C, 2 ≤ n-label i)
    (J : Finset ℕ) (a b d : ℕ → ℕ)
    (cover : ∀ p ∈ medium w (Nat.sqrt n), ∃ j ∈ J, p ∈ medium (a j) (b j))
    (ht : ∀ j ∈ J, band n (a j) (b j) C < (a j+1)^(d j+1)) :
    (support m F).card ≤ F.card + (wins n m).card + ∑ j ∈ J, d j := by
  let T := fun j => C.filter (fun i => (n-label i).minFac ∈ medium (a j) (b j))
  have hh : support m F \ chosen n m ⊆ J.biUnion T := by
    intro i hi
    obtain ⟨hi,hx⟩ := mem_sdiff.mp hi
    have h2 := hs i (hsub hi)
    obtain ⟨hr,ha⟩ := mem_filter.mp (hc (hsub hi))
    have hp : ¬ (n-label i).Prime := fun hp => hx (mem_filter.mpr ⟨hr,hp⟩)
    have hl : w < (n-label i).minFac := (residue_iff (by omega) h2).mpr ha
    have hu : (n-label i).minFac^2 ≤ n :=
      (Nat.minFac_sq_le_self (by omega) hp).trans (Nat.sub_le _ _)
    rw [sq] at hu
    obtain ⟨j,hj,hj'⟩ := cover _ (mem_filter.mpr
      ⟨mem_Ioc.mpr ⟨hl,Nat.le_sqrt.mpr hu⟩,Nat.minFac_prime (by omega)⟩)
    exact mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨hsub hi,hj'⟩⟩
  rw [wins_induced n hm]
  exact (support_bound hf (chosen n m)).trans (Nat.add_le_add_left
    ((card_le_card hh).trans (card_biUnion_le.trans
      (sum_le_sum (fun j hj => band_count hs (ht j hj))))) _)

#print axioms band_count
#print axioms band_steps
end Josephus
end

section
open Finset
namespace Josephus

noncomputable def bandPrice (n : ℕ) (C : Finset ℕ) (j : ℕ) :=
  Nat.log (2^j+1) (band n (2^j) (min (Nat.sqrt n) (2^(j+1))) C)

noncomputable def bandScore (n a : ℕ) :=
  let m := (Nat.log 2 n)^3
  let F := induced m (allowed n m (2^a))
  let C := support m F
  C.card - (F.card + ∑ j ∈ Icc a (Nat.log 2 (Nat.sqrt n)), bandPrice n C j)

theorem score_lower {n : ℕ} (hn : 262144 ≤ n) (a : ℕ) :
    bandScore n a ≤ (wins n ((Nat.log 2 n)^3)).card := by
  let k := Nat.log 2 n
  let F := induced (k^3) (allowed n (k^3) (2^a))
  let C := support (k^3) F
  have hk : 18 ≤ k := Nat.le_log_of_pow_le Nat.one_lt_two (show 2^18 ≤ n from hn)
  have hm : 2 ≤ k^3 := (show 2 ≤ 18^3 by decide).trans (Nat.pow_le_pow_left hk 3)
  have hc : C ⊆ allowed n (k^3) (2^a) := support_in Subset.rfl
  have hs (i : ℕ) (hi : i ∈ C) : 2 ≤ n-label i := by
    have h := label_le hk (mem_range.mp (mem_filter.mp (hc hi)).1)
    have h1 := (limit k hk).2.1
    have h2 := (growth k hk).trans (Nat.pow_log_le_self 2 (by omega : n ≠ 0))
    omega
  have h := band_steps hm (show F ⊆ Icc 1 (k^3) from filter_subset _ _) Subset.rfl hc hs
    (Icc a (Nat.log 2 (Nat.sqrt n))) (fun j => 2^j)
    (fun j => min (Nat.sqrt n) (2^(j+1))) (bandPrice n C)
  have hh : C.card ≤ F.card + (wins n (k^3)).card +
      ∑ j ∈ Icc a (Nat.log 2 (Nat.sqrt n)), bandPrice n C j := by
    apply h
    · intro p hp
      obtain ⟨hp,hprime⟩ := mem_filter.mp hp
      obtain ⟨h1,h2⟩ := mem_Ioc.mp hp
      have h3 := hprime.two_le
      have h4 : 2^a ≤ p-1 := by omega
      have h5 := Nat.pow_log_le_self 2 (by omega : p-1 ≠ 0)
      have h6 := Nat.lt_pow_succ_log_self Nat.one_lt_two (p-1)
      exact ⟨Nat.log 2 (p-1),mem_Icc.mpr ⟨Nat.le_log_of_pow_le Nat.one_lt_two h4,
        Nat.log_mono_right (by omega)⟩,mem_filter.mpr ⟨mem_Ioc.mpr
          ⟨by omega,le_min h2 (by omega)⟩,hprime⟩⟩
    · intro j _
      exact Nat.lt_pow_succ_log_self (by have : 0 < (2:ℕ)^j := (by positivity); omega) _
  change C.card - (F.card + ∑ j ∈ Icc a (Nat.log 2 (Nat.sqrt n)), bandPrice n C j) ≤
    (wins n (k^3)).card
  omega

/-- A sufficient comparison at an early cutoff. Its premise actually fails
    at n = 16651808 in the external evaluation. See the later two-score test. -/
theorem frozen_of_score
    (h : ∀ n : ℕ, 262144 ≤ n → Even n →
      Nat.log 2 n / 3 ≤ bandScore n (Nat.log 2 n / 3 + 2)) : Frozen := by
  apply reduction.mpr
  intro n hn he
  exact (h n hn he).trans (score_lower hn _)

#print axioms score_lower
#print axioms frozen_of_score
end Josephus
end

section
open Finset
namespace Josephus

noncomputable def edgeProd (n m c : ℕ) :=
  (n-label (pos c 0 m))*(n-label (pos c 1 m))

noncomputable def edgeBand (n m a b : ℕ) (F : Finset ℕ) :=
  Nat.gcd ((∏ p ∈ medium a b, p)^(2*F.card)) (∏ c ∈ F, edgeProd n m c)

noncomputable def touched (n m a b : ℕ) (F : Finset ℕ) := by
  classical
  exact F.filter fun c => ∃ p ∈ medium a b, p ∣ edgeProd n m c

theorem edge_count {n m a b d : ℕ} {F : Finset ℕ}
    (hs : ∀ c ∈ F, 0 < edgeProd n m c)
    (ht : edgeBand n m a b F < (a+1)^(d+1)) :
    (touched n m a b F).card ≤ d := by
  classical
  let B := touched n m a b F
  let M := ∏ p ∈ medium a b, p
  have hh (c : ℕ) : ∃ p, c ∈ B → p ∈ medium a b ∧ p ∣ edgeProd n m c := by
    by_cases h : c ∈ B
    · obtain ⟨p,hp,hd⟩ := (mem_filter.mp h).2
      exact ⟨p,fun _ => ⟨hp,hd⟩⟩
    exact ⟨1,fun h' => (h h').elim⟩
  choose f hf using hh
  have hb : B ⊆ F := filter_subset _ _
  have hm : (∏ i ∈ B, f i) ∣ M^(2*F.card) := by
    have h : (∏ i ∈ B, f i) ∣ ∏ _i ∈ B, M :=
      prod_dvd_prod_of_dvd _ _ fun i hi => dvd_prod_of_mem id (hf i hi).1
    rw [prod_const] at h
    exact h.trans (pow_dvd_pow M ((card_le_card hb).trans (by omega)))
  have he : (∏ i ∈ B, f i) ∣ ∏ i ∈ F, edgeProd n m i := by
    exact (prod_dvd_prod_of_dvd f (edgeProd n m) (s := B) (fun i hi => (hf i hi).2)).trans
      (prod_dvd_prod_of_subset B F _ hb)
  have hg : (∏ i ∈ B, f i) ∣ edgeBand n m a b F := Nat.dvd_gcd hm he
  have hpos : 0 < edgeBand n m a b F := Nat.gcd_pos_of_pos_right _ (prod_pos hs)
  have hlow : (a+1)^B.card ≤ ∏ i ∈ B, f i := by
    rw [← prod_const]
    exact prod_le_prod (fun i hi => (mem_Ioc.mp (mem_filter.mp (hf i hi).1).1).1)
  by_contra! h
  exact (not_lt_of_ge ((Nat.pow_le_pow_right (show 0 < a+1 by omega) h).trans
    (hlow.trans (Nat.le_of_dvd hpos hg)))) ht

theorem bad_mark {n m w i : ℕ} (hi : i ∈ allowed n m w) (hx : i ∉ chosen n m)
    (h2 : 2 ≤ n-label i) :
    ∃ p ∈ medium w (Nat.sqrt n), p ∣ n-label i := by
  obtain ⟨hr,ha⟩ := mem_filter.mp hi
  have hp : ¬ (n-label i).Prime := fun hp => hx (mem_filter.mpr ⟨hr,hp⟩)
  have hl : w < (n-label i).minFac := (residue_iff (by omega) h2).mpr ha
  have hu : (n-label i).minFac^2 ≤ n :=
    (Nat.minFac_sq_le_self (by omega) hp).trans (Nat.sub_le _ _)
  rw [sq] at hu
  exact ⟨_,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl,Nat.le_sqrt.mpr hu⟩,
    Nat.minFac_prime (by omega)⟩,Nat.minFac_dvd _⟩

theorem edge_steps {n m w : ℕ} {F : Finset ℕ} (hm : 2 ≤ m)
    (hf : F ⊆ induced m (allowed n m w))
    (hs : ∀ i ∈ allowed n m w, 2 ≤ n-label i)
    (J : Finset ℕ) (a b d : ℕ → ℕ)
    (cover : ∀ p ∈ medium w (Nat.sqrt n), ∃ j ∈ J, p ∈ medium (a j) (b j))
    (ht : ∀ j ∈ J, edgeBand n m (a j) (b j) F < (a j+1)^(d j+1)) :
    F.card ≤ (wins n m).card + ∑ j ∈ J, d j := by
  classical
  let T := fun j => touched n m (a j) (b j) F
  have hh : F ⊆ induced m (chosen n m) ∪ J.biUnion T := by
    intro c hc
    obtain ⟨hr,h0,h1⟩ := mem_filter.mp (hf hc)
    by_cases hg : pos c 0 m ∈ chosen n m
    · by_cases hg' : pos c 1 m ∈ chosen n m
      · exact mem_union_left _ (mem_filter.mpr ⟨hr,hg,hg'⟩)
      obtain ⟨p,hp,hd⟩ := bad_mark h1 hg' (hs _ h1)
      obtain ⟨j,hj,hpj⟩ := cover p hp
      exact mem_union_right _ (mem_biUnion.mpr ⟨j,hj,mem_filter.mpr
        ⟨hc,p,hpj,dvd_mul_of_dvd_right hd _⟩⟩)
    obtain ⟨p,hp,hd⟩ := bad_mark h0 hg (hs _ h0)
    obtain ⟨j,hj,hpj⟩ := cover p hp
    exact mem_union_right _ (mem_biUnion.mpr ⟨j,hj,mem_filter.mpr
      ⟨hc,p,hpj,dvd_mul_of_dvd_left hd _⟩⟩)
  have hp (c : ℕ) (hc : c ∈ F) : 0 < edgeProd n m c := by
    obtain ⟨_,h0,h1⟩ := mem_filter.mp (hf hc)
    exact Nat.mul_pos (lt_of_lt_of_le (by decide) (hs _ h0)) (lt_of_lt_of_le (by decide) (hs _ h1))
  rw [wins_induced n hm]
  exact (card_le_card hh).trans ((card_union_le _ _).trans (Nat.add_le_add_left
    (card_biUnion_le.trans (sum_le_sum (fun j hj => edge_count hp (ht j hj)))) _))

#print axioms edge_count
#print axioms edge_steps
end Josephus
end

section
open Finset
namespace Josephus

noncomputable def pairPrice (n m : ℕ) (C : Finset ℕ) (j : ℕ) :=
  Nat.log (2^j+1) (edgeBand n m (2^j) (min (Nat.sqrt n) (2^(j+1))) C)

noncomputable def pairScore (n a : ℕ) :=
  let m := (Nat.log 2 n)^3
  let F := induced m (allowed n m (2^a))
  F.card - ∑ j ∈ Icc a (Nat.log 2 (Nat.sqrt n)), pairPrice n m F j

theorem pair_lower {n : ℕ} (hn : 262144 ≤ n) (a : ℕ) :
    pairScore n a ≤ (wins n ((Nat.log 2 n)^3)).card := by
  let k := Nat.log 2 n
  let F := induced (k^3) (allowed n (k^3) (2^a))
  have hk : 18 ≤ k := Nat.le_log_of_pow_le Nat.one_lt_two (show 2^18 ≤ n from hn)
  have hm : 2 ≤ k^3 := (show 2 ≤ 18^3 by decide).trans (Nat.pow_le_pow_left hk 3)
  have hs (i : ℕ) (hi : i ∈ allowed n (k^3) (2^a)) : 2 ≤ n-label i := by
    have h := label_le hk (mem_range.mp (mem_filter.mp hi).1)
    have h1 := (limit k hk).2.1
    have h2 := (growth k hk).trans (Nat.pow_log_le_self 2 (by omega : n ≠ 0))
    omega
  have h := edge_steps hm (show F ⊆ induced (k^3) (allowed n (k^3) (2^a)) from Subset.rfl) hs
    (Icc a (Nat.log 2 (Nat.sqrt n))) (fun j => 2^j)
    (fun j => min (Nat.sqrt n) (2^(j+1))) (pairPrice n (k^3) F)
  have hh : F.card ≤ (wins n (k^3)).card +
      ∑ j ∈ Icc a (Nat.log 2 (Nat.sqrt n)), pairPrice n (k^3) F j := by
    apply h
    · intro p hp
      obtain ⟨hp,hprime⟩ := mem_filter.mp hp
      obtain ⟨h1,h2⟩ := mem_Ioc.mp hp
      have h3 := hprime.two_le
      have h4 : 2^a ≤ p-1 := by omega
      have h5 := Nat.pow_log_le_self 2 (by omega : p-1 ≠ 0)
      have h6 := Nat.lt_pow_succ_log_self Nat.one_lt_two (p-1)
      exact ⟨Nat.log 2 (p-1),mem_Icc.mpr ⟨Nat.le_log_of_pow_le Nat.one_lt_two h4,
        Nat.log_mono_right (by omega)⟩,mem_filter.mpr ⟨mem_Ioc.mpr
          ⟨by omega,le_min h2 (by omega)⟩,hprime⟩⟩
    · intro j _
      exact Nat.lt_pow_succ_log_self (by have : 0 < (2:ℕ)^j := (by positivity); omega) _
  change F.card - (∑ j ∈ Icc a (Nat.log 2 (Nat.sqrt n)), pairPrice n (k^3) F j) ≤
    (wins n (k^3)).card
  omega

noncomputable def jointScore (n : ℕ) :=
  let a := (2*(Nat.log 2 n+1)+4)/5
  max (pairScore n a) (bandScore n a)

theorem joint_lower {n : ℕ} (hn : 262144 ≤ n) :
    jointScore n ≤ (wins n ((Nat.log 2 n)^3)).card :=
  max_le (pair_lower hn _) (score_lower hn _)

theorem frozen_of_joint
    (h : ∀ n : ℕ, 262144 ≤ n → Even n → Nat.log 2 n / 3 ≤ jointScore n) : Frozen := by
  exact reduction.mpr (fun n hn he => (h n hn he).trans (joint_lower hn))

#print axioms pair_lower
#print axioms joint_lower
#print axioms frozen_of_joint
end Josephus
end
end

section
open Finset
namespace Josephus

noncomputable def charges (n m : ℕ) (J E : Finset ℕ) :=
  ∑ j ∈ J, pairPrice n m E j

theorem edge_div_join {n m a b : ℕ} {U V : Finset ℕ} (hd : Disjoint U V) :
    edgeBand n m a b U * edgeBand n m a b V ∣ edgeBand n m a b (U ∪ V) := by
  unfold edgeBand
  rw [card_union_of_disjoint hd,mul_add,pow_add,prod_union hd]
  apply Nat.dvd_gcd
  · exact mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
  · exact mul_dvd_mul (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)

theorem edge_positive {n m a b : ℕ} {F : Finset ℕ}
    (hp : ∀ c ∈ F, 0 < edgeProd n m c) : 0 < edgeBand n m a b F :=
  Nat.gcd_pos_of_pos_right _ (prod_pos hp)

theorem charges_join {n m : ℕ} {U V : Finset ℕ} (J : Finset ℕ)
    (hd : Disjoint U V) (hp : ∀ c ∈ U ∪ V, 0 < edgeProd n m c) :
    charges n m J U + charges n m J V ≤ charges n m J (U ∪ V) := by
  unfold charges pairPrice
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro j _
  apply Nat.le_log_of_pow_le (by have : 0 < (2:ℕ)^j := (by positivity); omega)
  rw [pow_add]
  have hU : ∀ c ∈ U, 0 < edgeProd n m c := fun c h => hp c (mem_union_left _ h)
  have hV : ∀ c ∈ V, 0 < edgeProd n m c := fun c h => hp c (mem_union_right _ h)
  exact (Nat.mul_le_mul (Nat.pow_log_le_self _ (edge_positive hU).ne')
    (Nat.pow_log_le_self _ (edge_positive hV).ne')).trans
      (Nat.le_of_dvd (edge_positive hp) (edge_div_join hd))

theorem charge_bound {n m a : ℕ} {E : Finset ℕ} (hm : 2 ≤ m)
    (hf : E ⊆ induced m (allowed n m (2^a)))
    (hs : ∀ i ∈ allowed n m (2^a), 2 ≤ n-label i) :
    E.card ≤ (wins n m).card + charges n m (Icc a (Nat.log 2 (Nat.sqrt n))) E := by
  apply edge_steps hm hf hs _ (fun j => 2^j)
    (fun j => min (Nat.sqrt n) (2^(j+1))) (pairPrice n m E)
  · intro p hp
    obtain ⟨hp,hprime⟩ := mem_filter.mp hp
    obtain ⟨h1,h2⟩ := mem_Ioc.mp hp
    have h3 := hprime.two_le
    have h4 : 2^a ≤ p-1 := by omega
    have h5 := Nat.pow_log_le_self 2 (by omega : p-1 ≠ 0)
    have h6 := Nat.lt_pow_succ_log_self Nat.one_lt_two (p-1)
    exact ⟨Nat.log 2 (p-1),mem_Icc.mpr ⟨Nat.le_log_of_pow_le Nat.one_lt_two h4,
      Nat.log_mono_right (by omega)⟩,mem_filter.mpr ⟨mem_Ioc.mpr
        ⟨by omega,le_min h2 (by omega)⟩,hprime⟩⟩
  · intro j _
    exact Nat.lt_pow_succ_log_self (by have : 0 < (2:ℕ)^j := (by positivity); omega) _

/-- Any candidate subset U is allowed. Integrality losses on that subset
    may also be refunded, without guessing individual final good endpoints. -/
theorem block_rebate {n m a : ℕ} {F U : Finset ℕ} (hm : 2 ≤ m)
    (hf : F ⊆ induced m (allowed n m (2^a)))
    (hs : ∀ i ∈ allowed n m (2^a), 2 ≤ n-label i) (hu : U ⊆ F) :
    let J := Icc a (Nat.log 2 (Nat.sqrt n))
    F.card + (charges n m J U - U.card) ≤ (wins n m).card + charges n m J F := by
  intro J
  have hp : ∀ c ∈ F, 0 < edgeProd n m c := by
    intro c hc
    obtain ⟨_,h0,h1⟩ := mem_filter.mp (hf hc)
    exact Nat.mul_pos (lt_of_lt_of_le (by decide) (hs _ h0)) (lt_of_lt_of_le (by decide) (hs _ h1))
  have eq : U ∪ (F \ U) = F := union_sdiff_of_subset hu
  have h := charges_join (n := n) (m := m) J (disjoint_sdiff : Disjoint U (F \ U))
    (by rw [eq]; exact hp)
  rw [eq] at h
  have h1 := charge_bound hm hf hs
  have h2 := charge_bound hm ((sdiff_subset : F \ U ⊆ F).trans hf) hs
  have h3 := card_sdiff_add_card_eq_card hu
  unfold J at *
  omega

#print axioms edge_div_join
#print axioms charges_join
#print axioms block_rebate
end Josephus
end

section
open Finset
namespace Josephus

/-- Reserve just one factor per remaining step. The unused powers can
    recover a triple occurrence on a single selected step. -/
noncomputable def draw (n m a b : ℕ) (F U : Finset ℕ) :=
  Nat.gcd ((∏ p ∈ medium a b, p)^(F.card + U.card)) (∏ c ∈ U, edgeProd n m c)
noncomputable def residualBand (n m a b : ℕ) (F U : Finset ℕ) :=
  edgeBand n m a b F / draw n m a b F U

theorem reserved_count {n m a b : ℕ} {F U : Finset ℕ} (hu : U ⊆ F)
    (hs : ∀ c ∈ F, 0 < edgeProd n m c) :
    (a+1)^(touched n m a b (F \ U)).card ≤ residualBand n m a b F U ∧
    draw n m a b F U ∣ edgeBand n m a b F := by
  classical
  let B := touched n m a b (F \ U)
  let M := ∏ p ∈ medium a b, p
  let Z := draw n m a b F U
  have hh (c : ℕ) : ∃ p, c ∈ B → p ∈ medium a b ∧ p ∣ edgeProd n m c := by
    by_cases h : c ∈ B
    · obtain ⟨p,hp,hd⟩ := (mem_filter.mp h).2
      exact ⟨p,fun _ => ⟨hp,hd⟩⟩
    exact ⟨1,fun h' => (h h').elim⟩
  choose f hf using hh
  have hb : B ⊆ F \ U := filter_subset _ _
  have hm : (∏ i ∈ B, f i) ∣ M^(F \ U).card := by
    have h : (∏ i ∈ B, f i) ∣ ∏ _i ∈ B, M :=
      prod_dvd_prod_of_dvd _ _ fun i hi => dvd_prod_of_mem id (hf i hi).1
    rw [prod_const] at h
    exact h.trans (pow_dvd_pow M (card_le_card hb))
  have he : (∏ i ∈ B, f i) ∣ ∏ i ∈ F \ U, edgeProd n m i :=
    (prod_dvd_prod_of_dvd f (edgeProd n m) (s := B) (fun i hi => (hf i hi).2)).trans
      (prod_dvd_prod_of_subset B (F \ U) _ hb)
  have hg : (∏ i ∈ B, f i) * Z ∣ edgeBand n m a b F := by
    apply Nat.dvd_gcd
    · have ht : Z ∣ M^(F.card+U.card) := Nat.gcd_dvd_left _ _
      have h := mul_dvd_mul hm ht
      rw [← pow_add,show (F \ U).card+(F.card+U.card)=2*F.card by
        have := card_sdiff_add_card_eq_card hu; omega] at h
      exact h
    · have ht : Z ∣ ∏ i ∈ U, edgeProd n m i := Nat.gcd_dvd_right _ _
      have h := mul_dvd_mul he ht
      rw [← prod_union (disjoint_sdiff.symm : Disjoint (F \ U) U),sdiff_union_of_subset hu] at h
      exact h
  have hpos : 0 < Z := Nat.gcd_pos_of_pos_right _ (prod_pos fun c hc => hs c (hu hc))
  have hlow : (a+1)^B.card ≤ ∏ i ∈ B, f i := by
    rw [← prod_const]
    exact prod_le_prod (fun i hi => (mem_Ioc.mp (mem_filter.mp (hf i hi).1).1).1)
  exact ⟨(Nat.le_div_iff_mul_le hpos).mpr
    ((Nat.mul_le_mul_right _ hlow).trans (Nat.le_of_dvd (edge_positive hs) hg)),
    (dvd_mul_left _ _).trans hg⟩

theorem reserved_price {n m a b : ℕ} {F U : Finset ℕ} (hu : U ⊆ F)
    (hs : ∀ c ∈ F, 0 < edgeProd n m c) (ha : 0 < a) :
    Nat.log (a+1) (residualBand n m a b F U) + Nat.log (a+1) (draw n m a b F U) ≤
      Nat.log (a+1) (edgeBand n m a b F) := by
  obtain ⟨hr,hg⟩ := reserved_count (a := a) (b := b) hu hs
  have hp : 0 < draw n m a b F U :=
    Nat.gcd_pos_of_pos_right _ (prod_pos fun c hc => hs c (hu hc))
  have hv := lt_of_lt_of_le (by positivity) hr
  apply Nat.le_log_of_pow_le (by omega)
  rw [pow_add]
  refine (Nat.mul_le_mul (Nat.pow_log_le_self _ hv.ne') (Nat.pow_log_le_self _ hp.ne')).trans ?_
  exact (Nat.div_mul_cancel hg).le

#print axioms reserved_count
#print axioms reserved_price
end Josephus
end

section
open Finset
namespace Josephus

noncomputable def restCharge (n m : ℕ) (F U : Finset ℕ) (j : ℕ) :=
  Nat.log (2^j+1) (residualBand n m (2^j) (min (Nat.sqrt n) (2^(j+1))) F U)
noncomputable def credit (n m : ℕ) (F U : Finset ℕ) (j : ℕ) :=
  Nat.log (2^j+1) (draw n m (2^j) (min (Nat.sqrt n) (2^(j+1))) F U)

theorem remaining_bound {n m a : ℕ} {F U : Finset ℕ} (hm : 2 ≤ m)
    (hf : F ⊆ induced m (allowed n m (2^a)))
    (hs : ∀ i ∈ allowed n m (2^a), 2 ≤ n-label i) (hu : U ⊆ F) :
    let J := Icc a (Nat.log 2 (Nat.sqrt n))
    F.card ≤ (wins n m).card + U.card + ∑ j ∈ J, restCharge n m F U j := by
  classical
  intro J
  let T := fun j => touched n m (2^j) (min (Nat.sqrt n) (2^(j+1))) (F \ U)
  have hh : F \ U ⊆ induced m (chosen n m) ∪ J.biUnion T := by
    intro c hc
    obtain ⟨hr,h0,h1⟩ := mem_filter.mp (hf (mem_sdiff.mp hc).1)
    by_cases hg : pos c 0 m ∈ chosen n m ∧ pos c 1 m ∈ chosen n m
    · exact mem_union_left _ (mem_filter.mpr ⟨hr,hg⟩)
    have ht : ∃ p ∈ medium (2^a) (Nat.sqrt n), p ∣ edgeProd n m c := by
      by_cases h : pos c 0 m ∈ chosen n m
      · obtain ⟨p,hp,hd⟩ := bad_mark h1 (fun h' => hg ⟨h,h'⟩) (hs _ h1)
        exact ⟨p,hp,dvd_mul_of_dvd_right hd _⟩
      obtain ⟨p,hp,hd⟩ := bad_mark h0 h (hs _ h0)
      exact ⟨p,hp,dvd_mul_of_dvd_left hd _⟩
    obtain ⟨p,hp,hd⟩ := ht
    obtain ⟨hp,hprime⟩ := mem_filter.mp hp
    obtain ⟨h1',h2⟩ := mem_Ioc.mp hp
    have h3 := hprime.two_le
    have h4 : 2^a ≤ p-1 := by omega
    have h5 := Nat.pow_log_le_self 2 (by omega : p-1 ≠ 0)
    have h6 := Nat.lt_pow_succ_log_self Nat.one_lt_two (p-1)
    exact mem_union_right _ (mem_biUnion.mpr ⟨Nat.log 2 (p-1),mem_Icc.mpr
      ⟨Nat.le_log_of_pow_le Nat.one_lt_two h4,Nat.log_mono_right (by omega)⟩,
      mem_filter.mpr ⟨hc,p,mem_filter.mpr ⟨mem_Ioc.mpr
        ⟨by omega,le_min h2 (by omega)⟩,hprime⟩,hd⟩⟩)
  have hp (c : ℕ) (hc : c ∈ F) : 0 < edgeProd n m c := by
    obtain ⟨_,h0,h1⟩ := mem_filter.mp (hf hc)
    exact Nat.mul_pos (lt_of_lt_of_le (by decide) (hs _ h0)) (lt_of_lt_of_le (by decide) (hs _ h1))
  have hq : (J.biUnion T).card ≤ ∑ j ∈ J, restCharge n m F U j := by
    refine card_biUnion_le.trans (sum_le_sum ?_)
    intro j _
    exact Nat.le_log_of_pow_le (by have : 0 < (2:ℕ)^j := (by positivity); omega)
      (reserved_count hu hp).1
  have h := (card_le_card hh).trans ((card_union_le _ _).trans (Nat.add_le_add_left hq _))
  rw [wins_induced n hm]
  have := card_sdiff_add_card_eq_card hu
  omega

theorem rebate_total {n m a : ℕ} {F U : Finset ℕ} (hm : 2 ≤ m)
    (hf : F ⊆ induced m (allowed n m (2^a)))
    (hs : ∀ i ∈ allowed n m (2^a), 2 ≤ n-label i) (hu : U ⊆ F) :
    let J := Icc a (Nat.log 2 (Nat.sqrt n))
    F.card + ((∑ j ∈ J, credit n m F U j) - U.card) ≤
      (wins n m).card + charges n m J F := by
  intro J
  have hp (c : ℕ) (hc : c ∈ F) : 0 < edgeProd n m c := by
    obtain ⟨_,h0,h1⟩ := mem_filter.mp (hf hc)
    exact Nat.mul_pos (lt_of_lt_of_le (by decide) (hs _ h0)) (lt_of_lt_of_le (by decide) (hs _ h1))
  have hq : (∑ j ∈ J, restCharge n m F U j) + (∑ j ∈ J, credit n m F U j) ≤
      charges n m J F := by
    rw [← sum_add_distrib]
    exact sum_le_sum (fun j _ => reserved_price hu hp (by positivity : 0 < (2:ℕ)^j))
  have h1 := remaining_bound hm hf hs hu
  have h2 := charge_bound hm hf hs
  unfold J at *
  omega

#print axioms remaining_bound
#print axioms rebate_total
end Josephus
end

section
open Finset
namespace Josephus

def Gentle (P : Finset ℕ) (x : ℕ) : Prop :=
  ∀ p ∈ P, ∀ q ∈ P, ¬ p*q ∣ x

def twoCheck (w y x : ℕ) := Nat.gcd ((∏ p ∈ medium w y, p)^2) x

theorem low_check {w y x : ℕ} (hx : 0 < x) (hy : y < (w+1)^2)
    (h : twoCheck w y x ≤ y) : Gentle (medium w y) x := by
  intro p hp q hq hd
  have h1 : w+1 ≤ p := (mem_Ioc.mp (mem_filter.mp hp).1).1
  have h2 : w+1 ≤ q := (mem_Ioc.mp (mem_filter.mp hq).1).1
  have hm : p*q ∣ (∏ r ∈ medium w y, r)^2 := by
    rw [sq]
    exact mul_dvd_mul (dvd_prod_of_mem id hp) (dvd_prod_of_mem id hq)
  have hg : p*q ∣ twoCheck w y x := Nat.dvd_gcd hm hd
  have hv : 0 < twoCheck w y x := Nat.gcd_pos_of_pos_right _ hx
  rw [sq] at hy
  exact (not_lt_of_ge ((Nat.mul_le_mul h1 h2).trans (Nat.le_of_dvd hv hg))) (h.trans_lt hy)

theorem clean_quotient {P : Finset ℕ} (hs : ∀ p ∈ P, p.Prime)
    {x p : ℕ} (h : Gentle P x) (hp : p ∈ P) (hd : p ∣ x) :
    (x/p).Coprime (∏ r ∈ P, r) := by
  apply Nat.Coprime.prod_right
  intro q hq
  apply Nat.Coprime.symm
  rw [(hs q hq).coprime_iff_not_dvd]
  intro hx
  exact h p hp q hq ((mul_dvd_mul (dvd_refl p) hx).trans (dvd_of_eq (Nat.mul_div_cancel' hd)))

theorem check_iff {w y x : ℕ} (hx : 0 < x) (hy : y < (w+1)^2) (hy' : 1 ≤ y) :
    twoCheck w y x ≤ y ↔ Gentle (medium w y) x := by
  refine ⟨low_check hx hy,fun h => ?_⟩
  let M := ∏ r ∈ medium w y, r
  change Nat.gcd (M^2) x ≤ y
  rw [Nat.gcd_comm]
  by_cases ht : ∃ p ∈ medium w y, p ∣ x
  · obtain ⟨p,hp,hd⟩ := ht
    have hc : (x/p).Coprime M :=
      clean_quotient (fun _ hh => (mem_filter.mp hh).2) h hp hd
    have hm : p ∣ M := dvd_prod_of_mem id hp
    have he : Nat.gcd ((x/p)*p) (M^2) = p :=
      Nat.gcd_mul_of_coprime_of_dvd (hc.pow_right 2)
        (hm.trans (dvd_pow_self M (by decide : 2 ≠ 0)))
    rw [Nat.div_mul_cancel hd] at he
    rw [he]
    exact (mem_Ioc.mp (mem_filter.mp hp).1).2
  · have hc : x.Coprime M := by
      apply Nat.Coprime.prod_right
      intro r hr
      exact ((mem_filter.mp hr).2.coprime_iff_not_dvd.mpr (fun hd => ht ⟨r,hr,hd⟩)).symm
    exact (hc.pow_right 2).gcd_eq_one.le.trans hy'

theorem gentle_unique {P : Finset ℕ} {x p q : ℕ} (h : Gentle P x)
    (hp : p ∈ P) (hq : q ∈ P) (h1 : p.Prime) (h2 : q.Prime)
    (h3 : p ∣ x) (h4 : q ∣ x) : p = q := by
  by_contra hn
  exact h p hp q hq (((Nat.coprime_primes h1 h2).mpr hn).mul_dvd_of_dvd_of_dvd h3 h4)

#print axioms check_iff
#print axioms gentle_unique
end Josephus
end

section
open Finset
namespace Josephus

theorem gentle_band {n m a b : ℕ} {E : Finset ℕ}
    (hg : ∀ i ∈ E, Gentle (medium a b) (edgeProd n m i)) :
    let t := (touched n m a b E).card
    (a+1)^t ≤ edgeBand n m a b E ∧ edgeBand n m a b E ≤ b^t := by
  classical
  intro t
  let T := touched n m a b E
  let P := medium a b
  let M := ∏ p ∈ P, p
  let x := edgeProd n m
  have hs : T ⊆ E := filter_subset _ _
  have hw (i : ℕ) : ∃ p, (i ∈ T → p ∈ P) ∧ (i ∉ T → p=1) ∧ p ∣ x i := by
    by_cases h : i ∈ T
    · obtain ⟨p,hp,hd⟩ := (mem_filter.mp h).2
      exact ⟨p,fun _ => hp,fun h' => (h' h).elim,hd⟩
    exact ⟨1,fun h' => (h h').elim,fun _ => rfl,one_dvd _⟩
  choose f hf using hw
  have hc : (∏ i ∈ E, x i / f i).Coprime M := by
    apply Nat.Coprime.prod_left
    intro i hi
    by_cases ht : i ∈ T
    · exact clean_quotient (fun _ h => (mem_filter.mp h).2) (hg i hi) ((hf i).1 ht)
        (hf i).2.2
    rw [(hf i).2.1 ht,Nat.div_one]
    apply Nat.Coprime.prod_right
    intro p hp
    exact ((mem_filter.mp hp).2.coprime_iff_not_dvd.mpr (fun hd =>
      ht (mem_filter.mpr ⟨hi,p,hp,hd⟩))).symm
  have he : ∏ i ∈ T, f i = ∏ i ∈ E, f i := prod_subset hs (fun i _ h => (hf i).2.1 h)
  have hd : (∏ i ∈ E, f i) ∣ M^(2*E.card) := by
    rw [← he]
    have hh : (∏ i ∈ T, f i) ∣ ∏ _i ∈ T, M :=
      prod_dvd_prod_of_dvd _ _ fun i h => dvd_prod_of_mem id ((hf i).1 h)
    rw [prod_const] at hh
    exact hh.trans (pow_dvd_pow M ((card_le_card hs).trans (by omega)))
  have hid := Nat.gcd_mul_of_coprime_of_dvd (hc.pow_right (2*E.card)) hd
  rw [← prod_mul_distrib,prod_congr (s₂ := E) (g := x) rfl
    (fun i _ => Nat.div_mul_cancel (hf i).2.2),Nat.gcd_comm,← he] at hid
  change edgeBand n m a b E = ∏ i ∈ T, f i at hid
  change (a+1)^T.card ≤ edgeBand n m a b E ∧ edgeBand n m a b E ≤ b^T.card
  rw [hid,← prod_const,← prod_const]
  exact ⟨prod_le_prod fun i hi => (mem_Ioc.mp (mem_filter.mp ((hf i).1 hi)).1).1,
    prod_le_prod fun i hi => (mem_Ioc.mp (mem_filter.mp ((hf i).1 hi)).1).2⟩

theorem log_excess {j t D : ℕ}
    (hlo : (2^j+1)^t ≤ D) (hhi : D ≤ (2^(j+1))^t) :
    let c := Nat.log (2^j+1) D
    t ≤ c ∧ j*(c-t) ≤ t ∧ (t ≤ j → c = t) := by
  intro c
  have hpos : 0 < (2:ℕ)^j := by positivity
  have hd : 0 < D := lt_of_lt_of_le (by positivity) hlo
  have hl : t ≤ c := Nat.le_log_of_pow_le (by omega) hlo
  refine ⟨hl,?_⟩
  by_cases he : c = t
  · simp [he]
  have hc : 0 < c := by omega
  have hs : (2^j)^c < (2^(j+1))^t :=
    (Nat.pow_lt_pow_left (show 2^j < (2:ℕ)^j+1 by omega) hc.ne').trans_le
      ((Nat.pow_log_le_self _ hd.ne').trans hhi)
  rw [← pow_mul,← pow_mul] at hs
  have hm : j*c < (j+1)*t := by
    by_contra! h
    exact (not_lt_of_ge (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) h)) hs
  rw [add_mul,one_mul] at hm
  have hx := Nat.mul_le_mul_left j hl
  have hh : j*(c-t) < t := by rw [Nat.mul_sub]; omega
  have hu := Nat.mul_le_mul_left j (show 1 ≤ c-t by omega)
  rw [mul_one] at hu
  exact ⟨hh.le,fun h => by omega⟩

#print axioms gentle_band
#print axioms log_excess
end Josephus
end

section
open Finset
namespace Josephus

def bands (a n : ℕ) := Icc a (Nat.log 2 (Nat.sqrt n))
def bins (n j : ℕ) := medium (2^j) (min (Nat.sqrt n) (2^(j+1)))
noncomputable def bandSteps (n m : ℕ) (E : Finset ℕ) (j : ℕ) :=
  touched n m (2^j) (min (Nat.sqrt n) (2^(j+1))) E

theorem bin_refine {n a j : ℕ} (hj : j ∈ bands a n) :
    bins n j ⊆ medium (2^a) (Nat.sqrt n) := by
  intro p hp
  obtain ⟨hp,hr⟩ := mem_filter.mp hp
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hp
  exact mem_filter.mpr ⟨mem_Ioc.mpr
    ⟨lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (mem_Icc.mp hj).1) hl,
     hu.trans (min_le_left _ _)⟩,hr⟩

theorem bin_index {n j p : ℕ} (hp : p ∈ bins n j) :
    Nat.log 2 (p-1) = j := by
  obtain ⟨h1,h2⟩ := mem_Ioc.mp (mem_filter.mp hp).1
  have h3 := (mem_filter.mp hp).2.two_le
  have h4 := h2.trans (min_le_right _ _)
  exact le_antisymm (Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow
    (by omega : p-1 ≠ 0) (show p-1 < 2^(j+1) by omega)))
    (Nat.le_log_of_pow_le Nat.one_lt_two (by omega))

theorem hit_partition {n m a : ℕ} {E : Finset ℕ}
    (hf : E ⊆ induced m (allowed n m (2^a)))
    (hs : ∀ i ∈ allowed n m (2^a), 2 ≤ n-label i ∧ Nat.sqrt n < n-label i)
    (hg : ∀ c ∈ E, Gentle (medium (2^a) (Nat.sqrt n)) (edgeProd n m c)) :
    ∑ j ∈ bands a n, (bandSteps n m E j).card = (E \ induced m (chosen n m)).card := by
  classical
  have hd : (↑(bands a n) : Set ℕ).PairwiseDisjoint (bandSteps n m E) := by
    intro j hj l hl hne
    apply disjoint_left.mpr
    intro c h1 h2
    obtain ⟨hc,p,hp,hp'⟩ := mem_filter.mp h1
    obtain ⟨_,q,hq,hq'⟩ := mem_filter.mp h2
    have he := gentle_unique (hg c hc) (bin_refine hj hp) (bin_refine hl hq)
      (mem_filter.mp hp).2 (mem_filter.mp hq).2 hp' hq'
    subst q
    exact hne ((bin_index (n := n) (j := j) hp).symm.trans (bin_index hq))
  rw [← card_biUnion hd]
  apply congrArg Finset.card
  ext c
  constructor
  · intro hi
    obtain ⟨j,hj,hc⟩ := mem_biUnion.mp hi
    obtain ⟨hc,p,hp,hdiv⟩ := mem_filter.mp hc
    refine mem_sdiff.mpr ⟨hc,fun hg' => ?_⟩
    obtain ⟨_,h0,h1⟩ := mem_filter.mp (hf hc)
    obtain ⟨_,hu,hv⟩ := mem_filter.mp hg'
    have hlt := (mem_Ioc.mp (mem_filter.mp (bin_refine hj hp)).1).2
    have hpr := (mem_filter.mp hp).2
    unfold edgeProd at hdiv
    rcases hpr.dvd_mul.mp hdiv with h|h
    · have he := ((mem_filter.mp hu).2.dvd_iff_eq hpr.ne_one).mp h
      have h2 := (hs _ h0).2
      omega
    · have he := ((mem_filter.mp hv).2.dvd_iff_eq hpr.ne_one).mp h
      have h2 := (hs _ h1).2
      omega
  · intro hi
    obtain ⟨hc,hx⟩ := mem_sdiff.mp hi
    obtain ⟨hr,h0,h1⟩ := mem_filter.mp (hf hc)
    have ht : ∃ p ∈ medium (2^a) (Nat.sqrt n), p ∣ edgeProd n m c := by
      by_cases h : pos c 0 m ∈ chosen n m
      · obtain ⟨p,hp,hd'⟩ := bad_mark h1
          (fun h' => hx (mem_filter.mpr ⟨hr,h,h'⟩)) (hs _ h1).1
        exact ⟨p,hp,dvd_mul_of_dvd_right hd' _⟩
      obtain ⟨p,hp,hd'⟩ := bad_mark h0 h (hs _ h0).1
      exact ⟨p,hp,dvd_mul_of_dvd_left hd' _⟩
    obtain ⟨p,hp,hdiv⟩ := ht
    obtain ⟨hp,hprime⟩ := mem_filter.mp hp
    obtain ⟨h1',h2⟩ := mem_Ioc.mp hp
    have h3 := hprime.two_le
    have h4 : 2^a ≤ p-1 := by omega
    have h5 := Nat.pow_log_le_self 2 (by omega : p-1 ≠ 0)
    have h6 := Nat.lt_pow_succ_log_self Nat.one_lt_two (p-1)
    exact mem_biUnion.mpr ⟨Nat.log 2 (p-1),mem_Icc.mpr
      ⟨Nat.le_log_of_pow_le Nat.one_lt_two h4,Nat.log_mono_right (by omega)⟩,
      mem_filter.mpr ⟨hc,p,mem_filter.mpr ⟨mem_Ioc.mpr
        ⟨by omega,le_min h2 (by omega)⟩,hprime⟩,hdiv⟩⟩

#print axioms hit_partition
end Josephus
end

section
open Finset
namespace Josephus

theorem joint_accuracy {n m a : ℕ} {E : Finset ℕ}
    (hf : E ⊆ induced m (allowed n m (2^a)))
    (hs : ∀ i ∈ allowed n m (2^a), 2 ≤ n-label i ∧ Nat.sqrt n < n-label i)
    (hg : ∀ c ∈ E, Gentle (medium (2^a) (Nat.sqrt n)) (edgeProd n m c)) :
    let H := (E \ induced m (chosen n m)).card
    let D := charges n m (bands a n) E
    H ≤ D ∧ a*(D-H) ≤ H ∧ (E.card ≤ a → D = H) := by
  intro H D
  let J := bands a n
  let t := fun j => (bandSteps n m E j).card
  let d := pairPrice n m E
  have h1 : ∑ j ∈ J, t j = H := hit_partition hf hs hg
  have he (j : ℕ) (hj : j ∈ J) :
      t j ≤ d j ∧ j * (d j - t j) ≤ t j ∧ (t j ≤ j → d j = t j) := by
    have hh : ∀ i ∈ E, Gentle (bins n j) (edgeProd n m i) :=
      fun i hi p hp q hq => hg i hi p (bin_refine hj hp) q (bin_refine hj hq)
    obtain ⟨hl,hu⟩ := gentle_band hh
    exact log_excess hl (hu.trans (Nat.pow_le_pow_left (min_le_right _ _) _))
  refine ⟨h1.symm.le.trans (sum_le_sum fun j h => (he j h).1),?_,?_⟩
  · have hx (j : ℕ) (hj : j ∈ J) : a*d j ≤ t j + a*t j := by
      have h2 := (Nat.mul_le_mul_right (d j - t j) (mem_Icc.mp hj).1).trans (he j hj).2.1
      rw [Nat.mul_sub] at h2
      omega
    have h2 := sum_le_sum hx
    rw [← mul_sum,sum_add_distrib,← mul_sum,h1] at h2
    change a * D ≤ H + a * H at h2
    rw [Nat.mul_sub]
    omega
  · intro h
    refine Eq.trans ?_ h1
    apply sum_congr rfl
    intro j hj
    have ht : t j ≤ E.card := card_le_card (filter_subset _ _)
    exact (he j hj).2.2 (ht.trans (h.trans (mem_Icc.mp hj).1))

#print axioms joint_accuracy
end Josephus
end

section
open Finset
namespace Josephus

def zexp (k : ℕ) := (2*(k+1)+4)/5
noncomputable def unchecked (n m a : ℕ) :=
  (induced m (allowed n m (2^a))).filter fun c =>
    twoCheck (2^a) (Nat.sqrt n) (edgeProd n m c) ≤ Nat.sqrt n

theorem original_scales {n k : ℕ} (hk : 18 ≤ k) (hn : 2^k ≤ n ∧ n < 2^(k+1)) :
    1 ≤ Nat.sqrt n ∧ Nat.sqrt n < (2^(zexp k)+1)^2 ∧
    ∀ i < k^3, 2 ≤ n-label i ∧ Nat.sqrt n < n-label i := by
  have h0 : 2^18 ≤ n := (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hk).trans hn.1
  have hy : 4 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
  have hsq := Nat.sqrt_le n
  have hs : 4*Nat.sqrt n ≤ n := (Nat.mul_le_mul_right _ hy).trans hsq
  refine ⟨by omega,?_,?_⟩
  · have he : 2^(k+1) ≤ ((2^(zexp k))^2)^2 := by
      rw [← pow_mul,← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by unfold zexp; omega)
    by_contra! h
    have hm := Nat.pow_le_pow_left ((Nat.pow_le_pow_left
      (show 2^(zexp k) ≤ (2:ℕ)^(zexp k)+1 by omega) 2).trans h) 2
    rw [sq (Nat.sqrt n)] at hm
    omega
  · intro i hi
    have h := label_le hk hi
    have h1 := (limit k hk).2.1
    have h2 := (growth k hk).trans hn.1
    omega

theorem all_wins_remain {n m a : ℕ} (hm : 2 ≤ m)
    (hz : 2^a ≤ Nat.sqrt n)
    (hs : ∀ i < m, 2 ≤ n-label i ∧ Nat.sqrt n < n-label i) :
    wins n m ⊆ unchecked n m a := by
  rw [wins_induced n hm]
  have hsub : chosen n m ⊆ allowed n m (2^a) := by
    intro i hi
    obtain ⟨hr,hp⟩ := mem_filter.mp hi
    obtain ⟨h2,hl⟩ := hs i (mem_range.mp hr)
    refine mem_filter.mpr ⟨hr,(residue_iff (by omega) h2).mp ?_⟩
    rw [hp.minFac_eq]
    omega
  intro c hc
  refine mem_filter.mpr ⟨induced_mono m hsub hc,?_⟩
  obtain ⟨_,hu,hv⟩ := mem_filter.mp hc
  obtain ⟨h0,hp⟩ := mem_filter.mp hu
  obtain ⟨h1,hq⟩ := mem_filter.mp hv
  have h2 := (hs _ (mem_range.mp h0)).2
  have h3 := (hs _ (mem_range.mp h1)).2
  have hm' : (∏ p ∈ medium (2^a) (Nat.sqrt n), p).Coprime (edgeProd n m c) := by
    apply Nat.Coprime.prod_left
    intro p h
    obtain ⟨hh,hr⟩ := mem_filter.mp h
    have ht := (mem_Ioc.mp hh).2
    apply hr.coprime_iff_not_dvd.mpr
    intro hd
    unfold edgeProd at hd
    rcases hr.dvd_mul.mp hd with h|h
    · have := (hp.dvd_iff_eq hr.ne_one).mp h
      omega
    · have := (hq.dvd_iff_eq hr.ne_one).mp h
      omega
  have : 0 < (2:ℕ)^a := by positivity
  exact (hm'.pow_left 2).gcd_eq_one.le.trans (by omega)

theorem source_data {n : ℕ} (hn : 262144 ≤ n) :
    let k := Nat.log 2 n
    let m := k^3
    let a := zexp k
    let R := unchecked n m a
    wins n m ⊆ R ∧
      (∀ i ∈ allowed n m (2^a), 2 ≤ n-label i ∧ Nat.sqrt n < n-label i) ∧
      ∀ c ∈ R, Gentle (medium (2^a) (Nat.sqrt n)) (edgeProd n m c) := by
  intro k m a R
  have hk : 18 ≤ k := Nat.le_log_of_pow_le Nat.one_lt_two (show 2^18 ≤ n from hn)
  have hkl : 2^k ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hku : n < 2^(k+1) := Nat.lt_pow_succ_log_self Nat.one_lt_two n
  have hm : 2 ≤ m := (show 2 ≤ 18^3 by decide).trans (Nat.pow_le_pow_left hk 3)
  have hz : 2^a ≤ Nat.sqrt n := by
    apply Nat.le_sqrt.mpr
    rw [← pow_add]
    exact (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by unfold a zexp; omega)).trans hkl
  obtain ⟨_,hy,hs⟩ := original_scales hk ⟨hkl,hku⟩
  have h2 : ∀ i ∈ allowed n m (2^a), 2 ≤ n-label i ∧ Nat.sqrt n < n-label i :=
    fun i hi => hs i (mem_range.mp (mem_filter.mp hi).1)
  refine ⟨all_wins_remain hm hz hs,h2,?_⟩
  intro c hc
  obtain ⟨hf,hh⟩ := mem_filter.mp hc
  obtain ⟨_,h0,h1⟩ := mem_filter.mp hf
  exact low_check (Nat.mul_pos (lt_of_lt_of_le (by decide) (h2 _ h0).1)
    (lt_of_lt_of_le (by decide) (h2 _ h1).1)) hy hh

#print axioms original_scales
#print axioms all_wins_remain
#print axioms source_data
end Josephus
end

section
open Finset
namespace Josephus

noncomputable def stripScore (n : ℕ) :=
  let k := Nat.log 2 n
  let a := zexp k
  let R := unchecked n (k^3) a
  R.card - charges n (k^3) (bands a n) R

theorem strip_precision {n : ℕ} (hn : 262144 ≤ n) :
    let k := Nat.log 2 n
    let a := zexp k
    let R := unchecked n (k^3) a
    let W := (wins n (k^3)).card
    let D := charges n (k^3) (bands a n) R
    W ≤ R.card ∧ R.card ≤ W+D ∧ a*D ≤ (a+1)*(R.card-W) ∧
    stripScore n ≤ W ∧ a*(W-stripScore n) ≤ R.card-W := by
  intro k a R W D
  obtain ⟨hw,hs,hg⟩ := source_data hn
  have hm : 2 ≤ k^3 := (show 2 ≤ 18^3 by decide).trans
    (Nat.pow_le_pow_left (Nat.le_log_of_pow_le Nat.one_lt_two (show 2^18 ≤ n from hn)) 3)
  have hf : R ⊆ induced (k^3) (allowed n (k^3) (2^a)) := filter_subset _ _
  have hh := joint_accuracy hf hs hg
  dsimp only at hh
  rw [← wins_induced n hm,card_sdiff_of_subset hw] at hh
  change R.card - W ≤ D ∧ a*(D-(R.card-W)) ≤ R.card-W ∧ _ at hh
  have h0 : W ≤ R.card := card_le_card hw
  have h1 := hh.2.1
  have h2 := Nat.mul_le_mul_left a hh.1
  refine ⟨h0,by omega,?_,?_,?_⟩
  · rw [add_mul,one_mul]
    rw [Nat.mul_sub] at h1
    omega
  · change R.card - D ≤ W
    omega
  · change a*(W-(R.card-D)) ≤ R.card-W
    exact (Nat.mul_le_mul_left a (show W-(R.card-D) ≤ D-(R.card-W) by omega)).trans h1

theorem exact_chunk {n : ℕ} (hn : 262144 ≤ n) :
    let k := Nat.log 2 n
    let a := zexp k
    let R := unchecked n (k^3) a
    ∀ E ⊆ R, E.card ≤ a →
      charges n (k^3) (bands a n) E = (E \ wins n (k^3)).card := by
  intro k a R E he hsize
  obtain ⟨_,hs,hg⟩ := source_data hn
  have hm : 2 ≤ k^3 := (show 2 ≤ 18^3 by decide).trans
    (Nat.pow_le_pow_left (Nat.le_log_of_pow_le Nat.one_lt_two (show 2^18 ≤ n from hn)) 3)
  have hf : R ⊆ induced (k^3) (allowed n (k^3) (2^a)) := filter_subset _ _
  rw [wins_induced n hm]
  exact (joint_accuracy (he.trans hf) hs (fun c h => hg c (he h))).2.2 hsize

theorem partition_formula {n : ℕ} (hn : 262144 ≤ n) :
    let k := Nat.log 2 n
    let a := zexp k
    let R := unchecked n (k^3) a
    ∀ (I : Finset ℕ) (E : ℕ → Finset ℕ), I.biUnion E = R →
      (↑I : Set ℕ).PairwiseDisjoint E → (∀ i ∈ I, (E i).card ≤ a) →
      (wins n (k^3)).card + ∑ i ∈ I, charges n (k^3) (bands a n) (E i) = R.card := by
  intro k a R I E hp hd hc
  let W := wins n (k^3)
  have hw : W ⊆ R := (source_data hn).1
  have h1 : ∀ i ∈ I, E i ⊆ R := by
    intro i hi v hv
    rw [← hp]
    exact mem_biUnion.mpr ⟨i,hi,hv⟩
  have h2 : (↑I : Set ℕ).PairwiseDisjoint (fun i => E i \ W) := by
    intro i hi j hj hne
    exact (hd hi hj hne).mono sdiff_subset sdiff_subset
  have h3 : (I.biUnion fun i => E i \ W) = R \ W := by
    rw [← hp]
    ext c
    simp only [mem_biUnion,mem_sdiff]
    grind
  have ht : (∑ i ∈ I, charges n (k^3) (bands a n) (E i)) = (R \ W).card := by
    rw [← h3,card_biUnion h2]
    exact sum_congr rfl fun i hi => exact_chunk hn _ (h1 i hi) (hc i hi)
  rw [ht,add_comm]
  exact card_sdiff_add_card_eq_card hw

#print axioms strip_precision
#print axioms exact_chunk
#print axioms partition_formula
end Josephus
end

section
open Finset
namespace Josephus

theorem bin_locate {n a p : ℕ} (hp : p ∈ medium (2^a) (Nat.sqrt n)) :
    ∃ j ∈ bands a n, p ∈ bins n j := by
  obtain ⟨hp,hprime⟩ := mem_filter.mp hp
  obtain ⟨h1,h2⟩ := mem_Ioc.mp hp
  have h3 := hprime.two_le
  have h4 : 2^a ≤ p-1 := by omega
  have h5 := Nat.pow_log_le_self 2 (by omega : p-1 ≠ 0)
  have h6 := Nat.lt_pow_succ_log_self Nat.one_lt_two (p-1)
  exact ⟨Nat.log 2 (p-1),mem_Icc.mpr ⟨Nat.le_log_of_pow_le Nat.one_lt_two h4,
    Nat.log_mono_right (by omega)⟩,mem_filter.mpr ⟨mem_Ioc.mpr
      ⟨by omega,le_min h2 (by omega)⟩,hprime⟩⟩

theorem singleton_cost {n m c j : ℕ} (hx : 0 < edgeProd n m c) :
    let M := ∏ p ∈ bins n j, p
    let x := edgeProd n m c
    ∀ t d : ℕ, d ∣ M^2 → d ∣ x → (2^j+1)^t ≤ d →
      t ≤ pairPrice n m {c} j := by
  intro M x t d hm hd hl
  apply Nat.le_log_of_pow_le (by have : 0 < (2:ℕ)^j := (by positivity); omega)
  unfold edgeBand
  rw [card_singleton,mul_one,prod_singleton]
  exact hl.trans (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hx) (Nat.dvd_gcd hm hd))

theorem two_cost {n m a c : ℕ} (hx : 0 < edgeProd n m c)
    (h : ¬ Gentle (medium (2^a) (Nat.sqrt n)) (edgeProd n m c)) :
    2 ≤ charges n m (bands a n) {c} := by
  unfold Gentle at h
  push Not at h
  obtain ⟨p,hp,q,hq,hd⟩ := h
  obtain ⟨i,hi,hip⟩ := bin_locate hp
  obtain ⟨j,hj,hjq⟩ := bin_locate hq
  have hlo {l r : ℕ} (h : r ∈ bins n l) : 2^l+1 ≤ r :=
    (mem_Ioc.mp (mem_filter.mp h).1).1
  have h1 {l r : ℕ} (hr : r ∈ bins n l) (ht : r ∣ edgeProd n m c) :
      1 ≤ pairPrice n m {c} l :=
    singleton_cost hx 1 r ((dvd_prod_of_mem id hr).trans
      (dvd_pow_self _ (by decide : 2 ≠ 0))) ht (by rw [pow_one]; exact hlo hr)
  by_cases he : i = j
  · subst j
    have hh : 2 ≤ pairPrice n m {c} i := by
      apply singleton_cost hx 2 (p*q) _ hd
      · rw [sq]; exact Nat.mul_le_mul (hlo hip) (hlo hjq)
      · rw [sq]; exact mul_dvd_mul (dvd_prod_of_mem id hip) (dvd_prod_of_mem id hjq)
    exact hh.trans (single_le_sum (f := pairPrice n m {c}) (fun _ _ => Nat.zero_le _) hi)
  · have hs : ({i,j} : Finset ℕ) ⊆ bands a n := insert_subset hi (singleton_subset_iff.mpr hj)
    have hh := sum_le_sum_of_subset_of_nonneg (f := pairPrice n m {c}) hs (fun _ _ _ => Nat.zero_le _)
    rw [sum_insert (by simpa using he : i ∉ ({j} : Finset ℕ)),sum_singleton] at hh
    exact (Nat.add_le_add (h1 hip ((dvd_mul_right p q).trans hd))
      (h1 hjq ((dvd_mul_left q p).trans hd))).trans hh

theorem many_cost {n m a : ℕ} {U : Finset ℕ}
    (hp : ∀ c ∈ U, 0 < edgeProd n m c)
    (h : ∀ c ∈ U, ¬ Gentle (medium (2^a) (Nat.sqrt n)) (edgeProd n m c)) :
    2*U.card ≤ charges n m (bands a n) U := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert c E hc ih =>
    have he : E ⊆ insert c E := subset_insert _ _
    have h1 := ih (fun i hi => hp i (he hi)) (fun i hi => h i (he hi))
    have h2 := two_cost (hp c (mem_insert_self _ _)) (h c (mem_insert_self _ _))
    have h3 := charges_join (n := n) (m := m) (bands a n)
      (show Disjoint {c} E from disjoint_singleton_left.mpr hc)
      (by rw [singleton_union]; exact hp)
    rw [singleton_union] at h3
    rw [card_insert_of_notMem hc]
    omega

#print axioms two_cost
#print axioms many_cost
end Josephus
end

section
open Finset
namespace Josephus

/-- The original, unclipped score gains at least one per discarded step.
    The discarded steps include all double hits, even across two bins. -/
theorem strip_gain {n : ℕ} (hn : 262144 ≤ n) :
    let k := Nat.log 2 n
    let a := zexp k
    let m := k^3
    let F := induced m (allowed n m (2^a))
    let R := unchecked n m a
    let J := bands a n
    2*(F \ R).card + charges n m J R ≤ charges n m J F ∧
    F.card + (F \ R).card ≤ stripScore n + charges n m J F ∧
    pairScore n a ≤ stripScore n := by
  intro k a m F R J
  have hk : 18 ≤ k := Nat.le_log_of_pow_le Nat.one_lt_two (show 2^18 ≤ n from hn)
  have hkl : 2^k ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hku : n < 2^(k+1) := Nat.lt_pow_succ_log_self Nat.one_lt_two n
  obtain ⟨hy,hz,_⟩ := original_scales hk ⟨hkl,hku⟩
  obtain ⟨_,hs,_⟩ := source_data hn
  have hp (c : ℕ) (hc : c ∈ F) : 0 < edgeProd n m c := by
    obtain ⟨_,h0,h1⟩ := mem_filter.mp hc
    exact Nat.mul_pos (lt_of_lt_of_le (by decide) (hs _ h0).1)
      (lt_of_lt_of_le (by decide) (hs _ h1).1)
  have ht : R ⊆ F := filter_subset _ _
  have eq : F \ R ∪ R = F := sdiff_union_of_subset ht
  have hj := charges_join (n := n) (m := m) J (disjoint_sdiff.symm : Disjoint (F \ R) R)
    (by rw [eq]; exact hp)
  rw [eq] at hj
  have hu : 2*(F \ R).card ≤ charges n m J (F \ R) := by
    refine many_cost (a := a) (fun c hc => hp c (mem_sdiff.mp hc).1) ?_
    intro c hc hg
    obtain ⟨hc,hx⟩ := mem_sdiff.mp hc
    exact hx (mem_filter.mpr ⟨hc,(check_iff (hp c hc) hz hy).mpr hg⟩)
  have h1 := card_sdiff_add_card_eq_card ht
  change _ ∧ F.card + (F \ R).card ≤ R.card - charges n m J R + charges n m J F ∧
    F.card - charges n m J F ≤ R.card - charges n m J R
  omega

theorem strip_sufficient
    (h : ∀ n : ℕ, 262144 ≤ n → Even n →
      let k := Nat.log 2 n
      let a := zexp k
      let R := unchecked n (k^3) a
      k/3 + charges n (k^3) (bands a n) R ≤ R.card) : Frozen := by
  apply reduction.mpr
  intro n hn he
  apply le_trans _ (strip_precision hn).2.2.2.1
  have ht := h n hn he
  dsimp only [stripScore] at *
  omega

#print axioms strip_gain
#print axioms strip_sufficient
end Josephus
end
end

section
open Finset
namespace Josephus

theorem mask_exists (P : Finset ℕ) (h : ∀ p ∈ P, p.Prime ∧ p ≠ 2) :
    ∃ A : ℤ, ∀ p ∈ P, jacobiSym A p = -1 := by
  have h₀ (p : ℕ) : ∃ a : ℕ, p ∈ P → jacobiSym (a:ℤ) p = -1 := by
    by_cases hp : p ∈ P
    · obtain ⟨hpr,h2⟩ := h p hp
      let : Fact p.Prime := ⟨hpr⟩
      have hne : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact h2
      obtain ⟨x,hx⟩ := FiniteField.exists_nonsquare (F := ZMod p) hne
      refine ⟨x.val,fun _ => ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr ?_⟩
      simpa using hx
    exact ⟨0,fun hp' => (hp hp').elim⟩
  choose f hf using h₀
  obtain ⟨A,hA⟩ := Nat.chineseRemainderOfFinset f id P (fun p hp => (h p hp).1.ne_zero)
    (fun p hp q hq hne => (Nat.coprime_primes (h p hp).1 (h q hq).1).mpr hne)
  refine ⟨A,fun p hp => ?_⟩
  have hs : A % p = f p % p := hA p hp
  rw [jacobiSym.mod_left' (show (A:ℤ) % p = (f p:ℤ) % p by exact_mod_cast hs)]
  exact hf p hp

theorem mask_product {A : ℤ} {f : ℕ → ℕ} {S : Finset ℕ}
    (hp : ∀ i ∈ S, 0 < f i)
    (hm : ∀ i ∈ S, jacobiSym A (f i) = -1) :
    jacobiSym A (∏ i ∈ S, f i) = (-1:ℤ)^S.card := by
  induction S using Finset.induction_on with
  | empty => simp [jacobiSym.one_right]
  | @insert i S hi ih =>
    have hsub : S ⊆ insert i S := subset_insert _ _
    have h1 := hp i (mem_insert_self _ _)
    have h2 (j) (hj : j ∈ S) := hp j (hsub hj)
    have h3 := ih h2 (fun j hj => hm j (hsub hj))
    rw [prod_insert hi,card_insert_of_notMem hi,jacobiSym.mul_right' A h1.ne'
      (prod_pos h2).ne',hm i (mem_insert_self _ _),h3,pow_succ']

#print axioms mask_exists
#print axioms mask_product
end Josephus
end

section
open Finset
namespace Josephus

theorem gentle_sign {n m a b : ℕ} {A : ℤ} (hA : ∀ p ∈ medium a b, jacobiSym A p = -1) {E : Finset ℕ}
    (hg : ∀ i ∈ E, Gentle (medium a b) (edgeProd n m i)) :
    let t := (touched n m a b E).card
    jacobiSym A (edgeBand n m a b E) = (-1:ℤ)^t := by
  classical
  intro t
  let T := touched n m a b E
  let P := medium a b
  let M := ∏ p ∈ P, p
  let x := edgeProd n m
  have hs : T ⊆ E := filter_subset _ _
  have hw (i : ℕ) : ∃ p, (i ∈ T → p ∈ P) ∧ (i ∉ T → p=1) ∧ p ∣ x i := by
    by_cases h : i ∈ T
    · obtain ⟨p,hp,hd⟩ := (mem_filter.mp h).2
      exact ⟨p,fun _ => hp,fun h' => (h' h).elim,hd⟩
    exact ⟨1,fun h' => (h h').elim,fun _ => rfl,one_dvd _⟩
  choose f hf using hw
  have hc : (∏ i ∈ E, x i / f i).Coprime M := by
    apply Nat.Coprime.prod_left
    intro i hi
    by_cases ht : i ∈ T
    · exact clean_quotient (fun _ h => (mem_filter.mp h).2) (hg i hi) ((hf i).1 ht)
        (hf i).2.2
    rw [(hf i).2.1 ht,Nat.div_one]
    apply Nat.Coprime.prod_right
    intro p hp
    exact ((mem_filter.mp hp).2.coprime_iff_not_dvd.mpr (fun hd =>
      ht (mem_filter.mpr ⟨hi,p,hp,hd⟩))).symm
  have he : ∏ i ∈ T, f i = ∏ i ∈ E, f i := prod_subset hs (fun i _ h => (hf i).2.1 h)
  have hd : (∏ i ∈ E, f i) ∣ M^(2*E.card) := by
    rw [← he]
    have hh : (∏ i ∈ T, f i) ∣ ∏ _i ∈ T, M :=
      prod_dvd_prod_of_dvd _ _ fun i h => dvd_prod_of_mem id ((hf i).1 h)
    rw [prod_const] at hh
    exact hh.trans (pow_dvd_pow M ((card_le_card hs).trans (by omega)))
  have hid := Nat.gcd_mul_of_coprime_of_dvd (hc.pow_right (2*E.card)) hd
  rw [← prod_mul_distrib,prod_congr (s₂ := E) (g := x) rfl
    (fun i _ => Nat.div_mul_cancel (hf i).2.2),Nat.gcd_comm,← he] at hid
  change edgeBand n m a b E = ∏ i ∈ T, f i at hid
  rw [hid]
  exact mask_product (fun i hi => (mem_filter.mp ((hf i).1 hi)).2.pos)
    (fun i hi => hA _ ((hf i).1 hi))

def adjust (d : ℕ) (s : ℤ) := if s = (-1:ℤ)^d then d else d-1

theorem correct_sign {j t D : ℕ} {s : ℤ} (hlo : (2^j+1)^t ≤ D)
    (hhi : D ≤ (2^(j+1))^t) (hs : s = (-1:ℤ)^t) :
    let d := Nat.log (2^j+1) D
    t ≤ adjust d s ∧ adjust d s ≤ d ∧ (t ≤ 2*j → adjust d s = t) := by
  intro d
  have hl : t ≤ d := (log_excess hlo hhi).1
  have hle : t ≤ adjust d s := by
    by_cases h : t = d
    · simp [adjust,hs,h]
    unfold adjust
    split <;> omega
  refine ⟨hle,by unfold adjust; split <;> omega,?_⟩
  intro ht
  have hpos : 0 < D := lt_of_lt_of_le (by positivity) hlo
  have ht' : d < t+2 := by
    by_contra! hh
    have h1 : (2^j)^(t+2) < (2^(j+1))^t :=
      (Nat.pow_lt_pow_left (show 2^j < (2:ℕ)^j+1 by omega) (by omega : t+2 ≠ 0)).trans_le
        ((Nat.pow_le_pow_right (by positivity : 0 < (2:ℕ)^j+1) hh).trans
        ((Nat.pow_log_le_self _ hpos.ne').trans hhi))
    rw [← pow_mul,← pow_mul,mul_add,add_mul,one_mul] at h1
    exact (not_lt_of_ge (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega))) h1
  rcases (show d=t ∨ d=t+1 by omega) with h|h
  · simp [adjust,h,hs]
  · have h0 : (-1:ℤ)^t ≠ 0 := pow_ne_zero _ (by decide)
    have he : (-1:ℤ)^t ≠ (-1:ℤ)^(t+1) := by
      rw [pow_succ,mul_neg_one]
      omega
    rw [adjust,hs,h,ite_eq_right he]
    omega

#print axioms gentle_sign
#print axioms correct_sign
end Josephus
end

section
open Finset
namespace Josephus

noncomputable def signedPrice (n m : ℕ) (A : ℤ) (E : Finset ℕ) (j : ℕ) :=
  let D := edgeBand n m (2^j) (min (Nat.sqrt n) (2^(j+1))) E
  adjust (Nat.log (2^j+1) D) (jacobiSym A D)

theorem signed_accuracy {n m a : ℕ} {A : ℤ} {E : Finset ℕ}
    (hf : E ⊆ induced m (allowed n m (2^a)))
    (hs : ∀ i ∈ allowed n m (2^a), 2 ≤ n-label i ∧ Nat.sqrt n < n-label i)
    (hg : ∀ c ∈ E, Gentle (medium (2^a) (Nat.sqrt n)) (edgeProd n m c))
    (ha : ∀ p ∈ medium (2^a) (Nat.sqrt n), jacobiSym A p = -1) :
    let H := (E \ induced m (chosen n m)).card
    let D := ∑ j ∈ bands a n, signedPrice n m A E j
    H ≤ D ∧ D ≤ charges n m (bands a n) E ∧ (E.card ≤ 2*a → D = H) := by
  intro H D
  let J := bands a n
  let t := fun j => (bandSteps n m E j).card
  let d := signedPrice n m A E
  have h1 : ∑ j ∈ J, t j = H := hit_partition hf hs hg
  have he (j : ℕ) (hj : j ∈ J) :
      t j ≤ d j ∧ d j ≤ pairPrice n m E j ∧ (t j ≤ 2*j → d j = t j) := by
    have hh : ∀ i ∈ E, Gentle (bins n j) (edgeProd n m i) :=
      fun i hi p hp q hq => hg i hi p (bin_refine hj hp) q (bin_refine hj hq)
    obtain ⟨hl,hu⟩ := gentle_band hh
    exact correct_sign hl (hu.trans (Nat.pow_le_pow_left (min_le_right _ _) _))
      (gentle_sign (fun p hp => ha p (bin_refine hj hp)) hh)
  refine ⟨h1.symm.le.trans (sum_le_sum fun j h => (he j h).1),
    sum_le_sum (fun j h => (he j h).2.1),?_⟩
  intro h
  refine Eq.trans ?_ h1
  apply sum_congr rfl
  intro j hj
  have ht : t j ≤ E.card := card_le_card (filter_subset _ _)
  exact (he j hj).2.2 (ht.trans (h.trans (Nat.mul_le_mul_left 2 (mem_Icc.mp hj).1)))

theorem double_chunk {n : ℕ} (hn : 262144 ≤ n) :
    let k := Nat.log 2 n
    let m := k^3
    let a := zexp k
    let R := unchecked n m a
    ∃ A : ℤ, (∀ p ∈ medium (2^a) (Nat.sqrt n), jacobiSym A p = -1) ∧
      ∀ E ⊆ R,
        let D := ∑ j ∈ bands a n, signedPrice n m A E j
        (E \ wins n m).card ≤ D ∧ D ≤ charges n m (bands a n) E ∧
          (E.card ≤ 2*a → D = (E \ wins n m).card) := by
  intro k m a R
  have hk : 18 ≤ k := Nat.le_log_of_pow_le Nat.one_lt_two (show 2^18 ≤ n from hn)
  have hm : 2 ≤ m := (show 2 ≤ 18^3 by decide).trans (Nat.pow_le_pow_left hk 3)
  have h2 : 2 ≤ (2:ℕ)^a := (show 2 ≤ (2:ℕ)^1 by decide).trans
    (Nat.pow_le_pow_right (by decide) (by unfold a zexp; omega))
  have hprime : ∀ p ∈ medium (2^a) (Nat.sqrt n), p.Prime ∧ p ≠ 2 := by
    intro p hp
    obtain ⟨hp,hpr⟩ := mem_filter.mp hp
    have hu := (mem_Ioc.mp hp).1
    exact ⟨hpr,by omega⟩
  obtain ⟨A,ha⟩ := mask_exists _ hprime
  obtain ⟨_,hs,hg⟩ := source_data hn
  have hf : R ⊆ induced m (allowed n m (2^a)) := filter_subset _ _
  refine ⟨A,ha,?_⟩
  intro E he
  rw [wins_induced n hm]
  exact signed_accuracy (he.trans hf) hs (fun c h => hg c (he h)) ha

#print axioms signed_accuracy
#print axioms double_chunk
end Josephus
end
end

section
open Finset
namespace Josephus

theorem full_touched {n m a : ℕ} {E : Finset ℕ}
    (hf : E ⊆ induced m (allowed n m (2^a)))
    (hs : ∀ i ∈ allowed n m (2^a), 2 ≤ n-label i ∧ Nat.sqrt n < n-label i) :
    touched n m (2^a) (Nat.sqrt n) E = E \ induced m (chosen n m) := by
  classical
  ext c
  simp only [touched,mem_filter,mem_sdiff]
  constructor
  · rintro ⟨hc,p,hp,hdiv⟩
    refine ⟨hc,fun hw => ?_⟩
    obtain ⟨_,h0,h1⟩ := mem_filter.mp (hf hc)
    obtain ⟨_,hu,hv⟩ := mem_filter.mp hw
    have hlt := (mem_Ioc.mp (mem_filter.mp hp).1).2
    have hpr := (mem_filter.mp hp).2
    unfold edgeProd at hdiv
    rcases hpr.dvd_mul.mp hdiv with h|h
    · have he := ((mem_filter.mp hu).2.dvd_iff_eq hpr.ne_one).mp h
      have h2 := (hs _ h0).2
      omega
    · have he := ((mem_filter.mp hv).2.dvd_iff_eq hpr.ne_one).mp h
      have h2 := (hs _ h1).2
      omega
  · rintro ⟨hc,hx⟩
    obtain ⟨hr,h0,h1⟩ := mem_filter.mp (hf hc)
    refine ⟨hc,?_⟩
    by_cases h : pos c 0 m ∈ chosen n m
    · obtain ⟨p,hp,hd⟩ := bad_mark h1
        (fun h' => hx (mem_filter.mpr ⟨hr,h,h'⟩)) (hs _ h1).1
      exact ⟨p,hp,dvd_mul_of_dvd_right hd _⟩
    obtain ⟨p,hp,hd⟩ := bad_mark h0 h (hs _ h0).1
    exact ⟨p,hp,dvd_mul_of_dvd_left hd _⟩

def signBit (s : ℤ) : ZMod 2 := if s=1 then 0 else 1

theorem signBit_pow (s : ℕ) : signBit ((-1:ℤ)^s) = (s : ZMod 2) := by
  rcases Nat.even_or_odd s with h|h
  · obtain ⟨t,rfl⟩ := h
    rw [← two_mul,pow_mul]
    norm_num [signBit]
    exact Or.inl (by decide)
  · obtain ⟨t,rfl⟩ := h
    rw [pow_succ,pow_mul]
    norm_num [signBit]
    exact Or.inl (by decide)

noncomputable def testBit (n m a : ℕ) (A : ℤ) (E : Finset ℕ) : ZMod 2 :=
  signBit ((-1:ℤ)^E.card * jacobiSym A (edgeBand n m (2^a) (Nat.sqrt n) E))

theorem test_bit {n : ℕ} (hn : 262144 ≤ n) :
    let k := Nat.log 2 n
    let m := k^3
    let a := zexp k
    ∀ A : ℤ, (∀ p ∈ medium (2^a) (Nat.sqrt n), jacobiSym A p = -1) →
    ∀ E ⊆ unchecked n m a, testBit n m a A E = ((E ∩ wins n m).card : ZMod 2) := by
  intro k m a A ha E he
  have hk : 18 ≤ k := Nat.le_log_of_pow_le Nat.one_lt_two (show 2^18 ≤ n from hn)
  have hm : 2 ≤ m := (show 2 ≤ 18^3 by decide).trans (Nat.pow_le_pow_left hk 3)
  obtain ⟨_,hs,hg⟩ := source_data hn
  have hf : E ⊆ induced m (allowed n m (2^a)) := he.trans (filter_subset _ _)
  have h := gentle_sign (n := n) (m := m) (E := E) ha (fun c hc => hg c (he hc))
  dsimp only at h
  rw [full_touched hf hs,← wins_induced n hm] at h
  have heq := card_sdiff_add_card_inter E (wins n m)
  rw [testBit,h,← pow_add,show E.card + (E \ wins n m).card =
      2*(E \ wins n m).card + (E ∩ wins n m).card by omega,pow_add,pow_mul]
  norm_num [signBit_pow]

#print axioms test_bit
end Josephus
end

section
open Finset
namespace Josephus

def paired {d : ℕ} (E : Finset ℕ) (x : ℕ → Fin d → ZMod 2) (i j : Fin d) :=
  E.filter fun c => x c i * x c j = 1

def probe {d : ℕ} (b : Finset ℕ → ZMod 2) (E : Finset ℕ) (x : ℕ → Fin d → ZMod 2) :
    Matrix (Fin d) (Fin d) (ZMod 2) := Matrix.of fun i j => b (paired E x i j)

theorem bit_sum (E : Finset ℕ) (f : ℕ → ZMod 2) :
    (↑(E.filter (fun c => f c = 1)).card : ZMod 2) = ∑ c ∈ E, f c := by
  calc
    _ = ∑ _ ∈ E.filter (fun c => f c = 1), (1 : ZMod 2) := by simp
    _ = _ := by
      rw [sum_filter]
      apply sum_congr rfl
      intro c _
      exact (show ∀ a : ZMod 2, (if a=1 then (1:ZMod 2) else 0) = a by decide) (f c)

theorem rank_probe {d : ℕ} {E W : Finset ℕ} {b : Finset ℕ → ZMod 2}
    (hb : ∀ T ⊆ E, b T = ((T ∩ W).card : ZMod 2)) (x : ℕ → Fin d → ZMod 2) :
    (probe b E x).rank ≤ (E ∩ W).card := by
  let S := E ∩ W
  let Y : Matrix (Fin d) S (ZMod 2) := Matrix.of fun i c => x c.val i
  have he : probe b E x = Y * Y.transpose := by
    ext i j
    have hset : paired E x i j ∩ W = S.filter (fun c => x c i * x c j = 1) := by
      ext c
      simp only [paired,S,mem_inter,mem_filter]
      tauto
    rw [probe, Matrix.of_apply, hb (paired E x i j) (filter_subset _ _),hset,
        bit_sum S (fun c => x c i * x c j), Matrix.mul_apply]
    exact (sum_attach S (fun c => x c i * x c j)).symm
  rw [he]
  exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width Y).trans_eq
    (Fintype.card_coe S))

theorem rank_split {n : ℕ} (hn : 262144 ≤ n) :
    let k := Nat.log 2 n
    let m := k^3
    let a := zexp k
    let R := unchecked n m a
    ∀ A : ℤ, (∀ p ∈ medium (2^a) (Nat.sqrt n), jacobiSym A p = -1) →
    ∀ E F : Finset ℕ, E ⊆ R → F ⊆ R → Disjoint E F →
    ∀ d e : ℕ, ∀ x : ℕ → Fin d → ZMod 2, ∀ y : ℕ → Fin e → ZMod 2,
    (probe (testBit n m a A) E x).rank + (probe (testBit n m a A) F y).rank ≤
      (wins n m).card := by
  intro k m a R A ha E F he hf hd d e x y
  have hb := test_bit hn A ha
  refine (Nat.add_le_add (rank_probe (fun T ht => hb T (ht.trans he)) x)
      (rank_probe (fun T ht => hb T (ht.trans hf)) y)).trans ?_
  have hj : Disjoint (E ∩ wins n m) (F ∩ wins n m) := hd.mono inter_subset_left inter_subset_left
  rw [← card_union_of_disjoint hj]
  exact card_le_card (union_subset inter_subset_right inter_subset_right)

#print axioms rank_probe
#print axioms rank_split
end Josephus
open Finset
namespace Josephus

theorem orient {n m a : ℕ} {E : Finset ℕ} (hm : 2 ≤ m)
    (hf : E ⊆ induced m (allowed n m (2^a)))
    (hs : ∀ i ∈ allowed n m (2^a), 2 ≤ n-label i ∧ Nat.sqrt n < n-label i)
    (hg : ∀ c ∈ E, Gentle (medium (2^a) (Nat.sqrt n)) (edgeProd n m c)) :
    let B := allowed n m (2^a) \ chosen n m
    let L := E.filter (fun c => pos c 0 m ∈ B)
    let U := E.filter (fun c => pos c 1 m ∈ B)
    Disjoint L U ∧ L ∪ U = E \ wins n m ∧
      ∑ v ∈ B, degree m E v = (E \ wins n m).card := by
  intro B L U
  have hd : Disjoint L U := by
    apply disjoint_left.mpr
    intro c hl hu
    obtain ⟨hc,h0⟩ := mem_filter.mp hl
    obtain ⟨h0,h0'⟩ := mem_sdiff.mp h0
    obtain ⟨h1,h1'⟩ := mem_sdiff.mp (mem_filter.mp hu).2
    obtain ⟨p,hp,hpu⟩ := bad_mark h0 h0' (hs _ h0).1
    obtain ⟨q,hq,hqv⟩ := bad_mark h1 h1' (hs _ h1).1
    exact hg c hc p hp q hq (mul_dvd_mul hpu hqv)
  have he : L ∪ U = E \ wins n m := by
    rw [wins_induced n hm]
    ext c
    by_cases hc : c ∈ E
    · obtain ⟨hr,h0,h1⟩ := mem_filter.mp (hf hc)
      simp only [mem_union,L,U,mem_filter,mem_sdiff,B,induced,hr,h0,h1,hc]
      tauto
    simp [L,U,hc]
  refine ⟨hd,he,?_⟩
  rw [incidence,← he,card_union_of_disjoint hd]

theorem boundary {n : ℕ} (hn : 262144 ≤ n) :
    let k := Nat.log 2 n
    let m := k^3
    let a := zexp k
    let B := allowed n m (2^a) \ chosen n m
    ∀ A : ℤ, (∀ p ∈ medium (2^a) (Nat.sqrt n), jacobiSym A p = -1) →
    ∀ E ⊆ unchecked n m a,
      testBit n m a A E = (E.card : ZMod 2) + ∑ v ∈ B, (degree m E v : ZMod 2) := by
  intro k m a B A ha E he
  have hm : 2 ≤ m := (show 2 ≤ 18^3 by decide).trans
    (Nat.pow_le_pow_left (Nat.le_log_of_pow_le Nat.one_lt_two (show 2^18 ≤ n from hn)) 3)
  obtain ⟨_,hs,hg⟩ := source_data hn
  have hf : E ⊆ induced m (allowed n m (2^a)) := he.trans (filter_subset _ _)
  have h := (orient hm hf hs (fun c hc => hg c (he hc))).2.2
  rw [test_bit hn A ha E he,← Nat.cast_sum,h]
  have hh := congrArg (fun t : ℕ => (t : ZMod 2)) (card_sdiff_add_card_inter E (wins n m))
  simp only [Nat.cast_add] at hh
  rw [← hh,add_comm ((E \ wins n m).card : ZMod 2),add_assoc,← two_mul,
      show (2:ZMod 2)=0 from by decide,zero_mul,add_zero]

#print axioms orient
#print axioms boundary
end Josephus
end

section
open Finset
namespace Josephus

noncomputable def activeHits (f : ℕ → ℕ) (a b : ℕ) (E : Finset ℕ) := by
  classical
  exact E.filter fun v => ∃ p ∈ medium a b, p ∣ f v

noncomputable def jointDivisor (f : ℕ → ℕ) (a b : ℕ) (E : Finset ℕ) :=
  Nat.gcd ((∏ p ∈ medium a b, p)^(2*E.card)) (∏ v ∈ E, f v)

theorem activeSign {a b : ℕ} {w : ℕ → ℕ} {A : ℤ} (hA : ∀ p ∈ medium a b, jacobiSym A p = -1) {E : Finset ℕ}
    (hg : ∀ i ∈ E, Gentle (medium a b) (w i)) :
    let t := (activeHits w a b E).card
    jacobiSym A (jointDivisor w a b E) = (-1:ℤ)^t := by
  classical
  intro t
  let T := activeHits w a b E
  let P := medium a b
  let M := ∏ p ∈ P, p
  let x := w
  have hs : T ⊆ E := filter_subset _ _
  have hw (i : ℕ) : ∃ p, (i ∈ T → p ∈ P) ∧ (i ∉ T → p=1) ∧ p ∣ x i := by
    by_cases h : i ∈ T
    · obtain ⟨p,hp,hd⟩ := (mem_filter.mp h).2
      exact ⟨p,fun _ => hp,fun h' => (h' h).elim,hd⟩
    exact ⟨1,fun h' => (h h').elim,fun _ => rfl,one_dvd _⟩
  choose f hf using hw
  have hc : (∏ i ∈ E, x i / f i).Coprime M := by
    apply Nat.Coprime.prod_left
    intro i hi
    by_cases ht : i ∈ T
    · exact clean_quotient (fun _ h => (mem_filter.mp h).2) (hg i hi) ((hf i).1 ht)
        (hf i).2.2
    rw [(hf i).2.1 ht,Nat.div_one]
    apply Nat.Coprime.prod_right
    intro p hp
    exact ((mem_filter.mp hp).2.coprime_iff_not_dvd.mpr (fun hd =>
      ht (mem_filter.mpr ⟨hi,p,hp,hd⟩))).symm
  have he : ∏ i ∈ T, f i = ∏ i ∈ E, f i := prod_subset hs (fun i _ h => (hf i).2.1 h)
  have hd : (∏ i ∈ E, f i) ∣ M^(2*E.card) := by
    rw [← he]
    have hh : (∏ i ∈ T, f i) ∣ ∏ _i ∈ T, M :=
      prod_dvd_prod_of_dvd _ _ fun i h => dvd_prod_of_mem id ((hf i).1 h)
    rw [prod_const] at hh
    exact hh.trans (pow_dvd_pow M ((card_le_card hs).trans (by omega)))
  have hid := Nat.gcd_mul_of_coprime_of_dvd (hc.pow_right (2*E.card)) hd
  rw [← prod_mul_distrib,prod_congr (s₂ := E) (g := x) rfl
    (fun i _ => Nat.div_mul_cancel (hf i).2.2),Nat.gcd_comm,← he] at hid
  change jointDivisor w a b E = ∏ i ∈ T, f i at hid
  rw [hid]
  exact mask_product (fun i hi => (mem_filter.mp ((hf i).1 hi)).2.pos)
    (fun i hi => hA _ ((hf i).1 hi))

def oddSupport (m : ℕ) (E : Finset ℕ) (V : Finset ℕ) :=
  V.filter fun v => (degree m E v : ZMod 2) = 1

noncomputable def thinBit (n m a : ℕ) (A : ℤ) (E : Finset ℕ) : ZMod 2 :=
  let D := oddSupport m E (allowed n m (2^a))
  (E.card : ZMod 2) + signBit (jacobiSym A
    (jointDivisor (fun v => n-label v) (2^a) (Nat.sqrt n) D))

theorem thin_eq {n : ℕ} (hn : 262144 ≤ n) :
    let k := Nat.log 2 n
    let m := k^3
    let a := zexp k
    ∀ A : ℤ, (∀ p ∈ medium (2^a) (Nat.sqrt n), jacobiSym A p = -1) →
    ∀ E ⊆ unchecked n m a, thinBit n m a A E = testBit n m a A E := by
  classical
  intro k m a A ha E he
  let V := allowed n m (2^a)
  let B := V \ chosen n m
  let D := oddSupport m E V
  let w := fun v => n-label v
  obtain ⟨_,hs,hg⟩ := source_data hn
  have hD (v : ℕ) (hv : v ∈ D) : Gentle (medium (2^a) (Nat.sqrt n)) (w v) := by
    have hd : degree m E v ≠ 0 := by
      intro h
      have ht := (mem_filter.mp hv).2
      simp [h] at ht
    intro p hp q hq hdiv
    apply hd
    have h0 : E.filter (fun c => pos c 0 m = v) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro c hc
      obtain ⟨h,e⟩ := mem_filter.mp hc
      apply hg c (he h) p hp q hq
      unfold edgeProd
      rw [e]
      exact dvd_mul_of_dvd_left hdiv _
    have h1 : E.filter (fun c => pos c 1 m = v) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro c hc
      obtain ⟨h,e⟩ := mem_filter.mp hc
      apply hg c (he h) p hp q hq
      unfold edgeProd
      rw [e]
      exact dvd_mul_of_dvd_right hdiv _
    simp [degree,h0,h1]
  have hset : activeHits w (2^a) (Nat.sqrt n) D = oddSupport m E B := by
    ext v
    constructor
    · intro hv
      obtain ⟨hd,p,hp,hdiv⟩ := mem_filter.mp hv
      obtain ⟨h0,ho⟩ := mem_filter.mp hd
      refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨h0,fun h => ?_⟩,ho⟩
      have heq := ((mem_filter.mp h).2.dvd_iff_eq (mem_filter.mp hp).2.ne_one).mp hdiv
      have hlt := (mem_Ioc.mp (mem_filter.mp hp).1).2
      have h2 := (hs _ h0).2
      omega
    · intro hv
      obtain ⟨hb,ho⟩ := mem_filter.mp hv
      obtain ⟨h0,h1⟩ := mem_sdiff.mp hb
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨h0,ho⟩,bad_mark h0 h1 (hs _ h0).1⟩
  have h := activeSign ha hD
  dsimp only at h
  rw [hset] at h
  rw [boundary hn A ha E he]
  change (E.card : ZMod 2) + signBit (jacobiSym A (jointDivisor w (2^a) (Nat.sqrt n) D)) = _
  rw [h,signBit_pow,oddSupport,bit_sum B (fun v => (degree m E v : ZMod 2))]

#print axioms activeSign
#print axioms thin_eq
end Josephus
end

section
open Finset
namespace Josephus

def crossMask {d e : ℕ} (b : Finset ℕ → ZMod 2) (E : Finset ℕ)
    (x : ℕ → Fin d → ZMod 2) (y : ℕ → Fin e → ZMod 2) :
    Matrix (Fin d) (Fin e) (ZMod 2) :=
  Matrix.of fun i j => b (E.filter (fun c => x c i * y c j = 1))

def columns {d : ℕ} (S : Finset ℕ) (x : ℕ → Fin d → ZMod 2) : Matrix (Fin d) S (ZMod 2) :=
  Matrix.of fun i c => x c.val i

theorem cross_eq {d e : ℕ} {E W : Finset ℕ} {b : Finset ℕ → ZMod 2}
    (hb : ∀ T ⊆ E, b T = ((T ∩ W).card : ZMod 2))
    (x : ℕ → Fin d → ZMod 2) (y : ℕ → Fin e → ZMod 2) :
    crossMask b E x y = columns (E ∩ W) x * (columns (E ∩ W) y).transpose := by
  ext i j
  have hset : E.filter (fun c => x c i * y c j = 1) ∩ W =
      (E ∩ W).filter (fun c => x c i * y c j = 1) := by
    ext c
    simp only [mem_inter,mem_filter]
    tauto
  rw [crossMask,Matrix.of_apply,hb _ (filter_subset _ _),hset,
      bit_sum (E ∩ W) (fun c => x c i * y c j), Matrix.mul_apply]
  exact (sum_attach (E ∩ W) (fun c => x c i * y c j)).symm

theorem defect {d e : ℕ} {S : Finset ℕ}
    (X : Matrix (Fin d) S (ZMod 2)) (U : Matrix (Fin e) (Fin d) (ZMod 2))
    (hu : U * (X * X.transpose) = 0) :
    (X * X.transpose).rank + (U * X).rank ≤ X.rank := by
  let f := U.mulVecLin
  let g := X.mulVecLin
  have hs : LinearMap.range (X * X.transpose).mulVecLin ≤
      LinearMap.range g ⊓ LinearMap.ker f := by
    apply le_inf
    · rw [Matrix.mulVecLin_mul]
      exact LinearMap.range_comp_le_range _ _
    · rintro v ⟨w,rfl⟩
      rw [LinearMap.mem_ker]
      change (U.mulVecLin.comp (X * X.transpose).mulVecLin) w = 0
      rw [← Matrix.mulVecLin_mul,hu]
      simp
  have h := f.rank_map_add_rank_inf_ker (LinearMap.range g)
  simp only [← Submodule.finrank_eq_rank] at h
  have h' : Module.finrank (ZMod 2) ((LinearMap.range g).map f) +
      Module.finrank (ZMod 2) (LinearMap.range g ⊓ LinearMap.ker f : Submodule (ZMod 2) _) =
      Module.finrank (ZMod 2) (LinearMap.range g) := by exact_mod_cast h
  rw [add_comm, Matrix.rank, Matrix.mulVecLin_mul,LinearMap.range_comp]
  exact (Nat.add_le_add_left (Submodule.finrank_mono hs) _).trans h'.le

theorem radical_bound {d e t : ℕ} {E W : Finset ℕ} {b : Finset ℕ → ZMod 2}
    (hb : ∀ T ⊆ E, b T = ((T ∩ W).card : ZMod 2))
    (x : ℕ → Fin d → ZMod 2) (y : ℕ → Fin t → ZMod 2)
    (U : Matrix (Fin e) (Fin d) (ZMod 2)) (hu : U * probe b E x = 0) :
    (probe b E x).rank + 2 * (crossMask b E (fun c => U.mulVec (x c)) y).rank
      ≤ (E ∩ W).card := by
  let S := E ∩ W
  let X := columns S x
  let Y := columns S y
  have hx : probe b E x = X * X.transpose := cross_eq hb x x
  have hy : crossMask b E (fun c => U.mulVec (x c)) y = (U * X) * Y.transpose := by
    rw [cross_eq hb]
    rfl
  rw [hx] at hu
  rw [hx,hy]
  have h1 := defect X U hu
  have h2 := Matrix.rank_mul_le_left (U * X) Y.transpose
  have h3 := Matrix.rank_mul_ge X X.transpose
  rw [Matrix.rank_transpose,Fintype.card_coe] at h3
  change _ ≤ S.card
  omega

#print axioms defect
#print axioms radical_bound
end Josephus
end

section
open Finset
namespace Josephus

structure Code (d e t : ℕ) where
  x : ℕ → Fin d → ZMod 2
  U : Matrix (Fin e) (Fin d) (ZMod 2)
  y : ℕ → Fin t → ZMod 2

def Code.accepts {d e t : ℕ} (C : Code d e t) (b : Finset ℕ → ZMod 2) (E : Finset ℕ) :=
  C.U * probe b E C.x = 0

noncomputable def Code.bound {d e t : ℕ} (C : Code d e t) (b : Finset ℕ → ZMod 2) (E : Finset ℕ) :=
  (probe b E C.x).rank +
      2 * (crossMask b E (fun c => C.U.mulVec (C.x c)) C.y).rank

theorem split_radical {n : ℕ} (hn : 262144 ≤ n) :
    let k := Nat.log 2 n
    let m := k^3
    let a := zexp k
    let R := unchecked n m a
    ∀ A : ℤ, (∀ p ∈ medium (2^a) (Nat.sqrt n), jacobiSym A p = -1) →
    let b := thinBit n m a A
    ∀ E F : Finset ℕ, E ⊆ R → F ⊆ R → Disjoint E F →
    ∀ d e t d' e' t' : ℕ, ∀ C : Code d e t, ∀ D : Code d' e' t',
    C.accepts b E → D.accepts b F →
    C.bound b E + D.bound b F ≤ (wins n m).card := by
  intro k m a R A ha b E F he hf hd d e t d' e' t' C D hc hd'
  have hb : ∀ T ⊆ R, b T = ((T ∩ wins n m).card : ZMod 2) :=
    fun T ht => (thin_eq hn A ha T ht).trans (test_bit hn A ha T ht)
  have h1 := radical_bound (fun T ht => hb T (ht.trans he)) C.x C.y C.U hc
  have h2 := radical_bound (fun T ht => hb T (ht.trans hf)) D.x D.y D.U hd'
  refine (Nat.add_le_add h1 h2).trans ?_
  have hj : Disjoint (E ∩ wins n m) (F ∩ wins n m) := hd.mono inter_subset_left inter_subset_left
  rw [← card_union_of_disjoint hj]
  exact card_le_card (union_subset inter_subset_right inter_subset_right)

#print axioms split_radical
end Josephus
end
