
import Short8

namespace GN53.Packets
open Finset Radial
open scoped Classical
set_option maxHeartbeats 1400000

lemma ap_escape {k n q : ℕ} (hlo : 2^k ≤ n) (hu : n < 2*2^k) (he : Even n)
    (hq : 0 < q) (hc : 4*q*(deficient k).card ≤ 2^k) :
    ∃ m : ℕ, 2^k ≤ m ∧ m < 2*2^k ∧ Even m ∧ m ∉ deficient k ∧ m ≡ n [MOD q] := by
  by_cases hn : n ∈ deficient k
  swap
  · exact ⟨n,hlo,hu,he,hn,Nat.ModEq.refl _⟩
  let d := 2*q
  let N := (2:ℕ)^k
  let a := (n-N)%d
  let f := fun i => N+a+i*d
  let V := deficient k
  have hd : 0 < d := by unfold d; omega
  have ha : a < d := Nat.mod_lt _ hd
  have hp : 1 ≤ V.card := card_pos.mpr ⟨_,hn⟩
  have hb : (V.card+1)*d ≤ N := by
    have h := Nat.mul_le_mul_right d (by omega : V.card+1 ≤ 2*V.card)
    change 4*q*V.card ≤ N at hc
    exact h.trans ((by unfold d; ring : 2*V.card*d = 4*q*V.card).le.trans hc)
  have hs : ∃ i ∈ range (V.card+1), f i ∉ V := by
    by_contra! hh
    have hinj : Set.InjOn f (range (V.card+1) : Set ℕ) := by
      intro i _ j _ hij
      exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have h := card_le_card_of_injOn f hh hinj
    rw [card_range] at h
    omega
  obtain ⟨i,hi,hf⟩ := hs
  have hm : f i ≡ n [MOD d] := by
    unfold f
    rw [Nat.add_mul_modulus_modEq_iff]
    have hh := (Nat.mod_modEq (n-N) d).add_left N
    rw [Nat.add_sub_of_le hlo] at hh
    exact hh
  have hh := (Nat.mul_le_mul_right d (show i+1 ≤ V.card+1 from mem_range.mp hi)).trans hb
  rw [add_mul,one_mul] at hh
  have h1 : N ≤ f i ∧ f i < 2*N := by unfold f; omega
  exact ⟨_,h1.1,h1.2,even_iff_two_dvd.mpr
    ((hm.dvd_iff (dvd_mul_right 2 q)).mpr (even_iff_two_dvd.mp he)),hf,hm.of_dvd (dvd_mul_left _ _)⟩

theorem escape (e : ℕ) :
    ∃ K : ℕ, 2200 ≤ K ∧ ∀ k ≥ K, ∀ n : ℕ, 2^k ≤ n → n < 2*2^k → Even n →
      ∀ q : ℕ, 0 < q → q ≤ (k+1)^e →
      ∃ m : ℕ, 2^k ≤ m ∧ m < 2*2^k ∧ Even m ∧ m ∉ deficient k ∧ m ≡ n [MOD q] := by
  obtain ⟨C,hC,K,hK,hs⟩ := deficient_polylog (e+1)
  obtain ⟨Z,hZ⟩ := exists_nat_gt (4*C)
  refine ⟨max K Z,hK.trans (le_max_left _ _),?_⟩
  intro k hk n hn hu he q hq hq'
  apply ap_escape hn hu he hq
  have h1 : 4*C ≤ (k:ℝ)+1 := hZ.le.trans (by
    exact_mod_cast (show Z ≤ k+1 by omega))
  have h2 := hs k (by omega)
  rw [pow_succ] at h2
  have h3 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (2:ℝ)^k)
  have h4 : 4*((k:ℝ)+1)^e*((deficient k).card:ℝ) ≤ (2:ℝ)^k := by
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < k+1)
    linarith only [h2,h3]
  refine le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hq')) ?_
  exact_mod_cast h4

def avoids (n p q H : ℕ) := ∀ d : ℕ, Nat.Prime d → d ≤ H → d ∣ q → ¬ d ∣ n-p

lemma avoid {k n m q p : ℕ} (hn : 2^k ≤ n) (hm : 2^k ≤ m)
    (he : m ≡ n [MOD q]) (hp : p ∈ pairs k m) : avoids n p q (2^k/2) := by
  obtain ⟨hp,_,_,hmp⟩ := mem_filter.mp hp
  have hlt := mem_range.mp hp
  intro d hd hdN hdq hd'
  have he' : m-p ≡ n-p [MOD q] := Nat.ModEq.sub_right (by omega) (by omega) he
  have := (Nat.prime_dvd_prime_iff_eq hd hmp).mp ((he'.dvd_iff hdq).mpr hd')
  omega

#print axioms escape


def Guarded (k n L W q : ℕ) : Prop :=
  ∃ p : ℕ → ℕ,
    (∀ i < k/3, L ≤ p i ∧ p i < L+W ∧ 5 ≤ p i ∧ p i < 2^k/2 ∧
      (p i).Prime ∧ avoids n (p i) q (2^k/2)) ∧
    ∀ f g : ℕ → ℕ, (∀ i < k/3, f i < 3 ∧ g i < 3) → (∃ i < k/3, f i ≠ g i) →
      k ≤ Nat.dist (code n (k/3) p f) (code n (k/3) p g) ∧
      Nat.dist (code n (k/3) p f) (code n (k/3) p g) + k ≤ n

lemma rebase {k n m q L W : ℕ} (hk : 20 ≤ k) (hn : 2^k ≤ n) (hm : 2^k ≤ m)
    (hmod : m ≡ n [MOD q])
    (hL : 2*(k/3)*W+k ≤ L) (hc : k+2*(k/3)*(L+W) ≤ 2^k)
    (h : limit k < (band k m 0 L W).card) : Guarded k n L W q := by
  obtain ⟨p,hp,hs,hsep⟩ := sourced (by omega : 0 < k) (by omega : 2 ≤ k/3) hL hc h
  have hb : ∀ i < k/3, p i ≤ n := by
    intro i hi
    have := mem_range.mp (mem_filter.mp (mem_filter.mp (hp i hi)).1).1
    omega
  have hr : Raw k m 0 (k/3) (2^k) p :=
    ⟨fun i hi => (mem_filter.mp (hp i hi)).1,by omega,hsep⟩
  refine ⟨p,?_,bridge (lt_of_lt_of_le (by positivity) hn) hb ?_⟩
  · intro i hi
    obtain ⟨h0,hl,hu⟩ := mem_filter.mp (hp i hi)
    obtain ⟨h1,h2,h3,_⟩ := mem_filter.mp h0
    exact ⟨by omega,by omega,h2,mem_range.mp h1,h3,avoid hn hm hmod h0⟩
  intro c hh he z
  by_cases hz : z=0
  · simpa [hz,shift] using hsep c hh he
  have hsmall := bound hr hh
  simp only [shift,Nat.cast_zero,sub_zero] at hsmall
  have hbig : (n:ℤ) ≤ |(n:ℤ)*z| := by
    rw [abs_mul,Nat.abs_cast]
    exact le_mul_of_one_le_right (by positivity) (by rw [abs_eq_max_neg]; omega)
  simp only [abs_eq_max_neg] at hsmall hbig ⊢
  omega

theorem every_residue (e : ℕ) :
    ∃ K : ℕ, 2200 ≤ K ∧ ∀ k ≥ K, ∀ n : ℕ, 2^k ≤ n → n < 2*2^k → Even n →
      ∀ q : ℕ, 0 < q → q ≤ (k+1)^e →
      ∃ m : ℕ, 2^k ≤ m ∧ m < 2*2^k ∧ Even m ∧ m ≡ n [MOD q] ∧
        len k < 1300*(wins k m).card*width k*(k+1)^2 ∧ (wins k m).Nonempty ∧
        ∀ i ∈ wins k m, FitsWindow k (tile k i) ∧
          Guarded k n (tile k i) (width k) q ∧
          2*limit k < (band k m 0 (tile k i) (width k)).card ∧
          ∀ p ∈ band k m 0 (tile k i) (width k), avoids n p q (2^k/2) := by
  obtain ⟨K,hK,hs⟩ := escape e
  obtain ⟨_,_,J,_,hw⟩ := short_windows 0
  refine ⟨max K J,hK.trans (le_max_left _ _),?_⟩
  intro k hk n hn hu he q hq hb
  obtain ⟨m,hm,hmu,hme,hgood,hmod⟩ := hs k (by omega) n hn hu he q hq hb
  obtain ⟨_,hne,hcount,hinside⟩ := (hw k (by omega)).2 m hm hmu hme hgood
  refine ⟨m,hm,hmu,hme,hmod,hcount,hne,?_⟩
  intro i hi
  obtain ⟨hf,hc,_⟩ := hinside i hi
  have hc' := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)) hc
  exact ⟨hf,rebase (by omega) hn hm hmod hf.1 hf.2 hc',hc,
    fun _ hp => avoid hn hm hmod (mem_filter.mp hp).1⟩
#print axioms every_residue


def trialLevel (k e : ℕ) := min (2^k/2) (e * Nat.log 2 (k+1))

lemma primorial_size (k e : ℕ) :
    primorial (trialLevel k e) ≤ (k+1)^(2*e) := by
  refine (primorial_le_four_pow _).trans ?_
  calc
    _ ≤ 4^(e*Nat.log 2 (k+1)) := Nat.pow_le_pow_right (by decide) (min_le_right _ _)
    _ = (2^Nat.log 2 (k+1))^(2*e) := by
      rw [show (4:ℕ)=2^2 by decide,←pow_mul,←pow_mul]
      ring_nf
    _ ≤ _ := Nat.pow_le_pow_left (Nat.pow_log_le_self _ (by omega)) _

lemma primorial_rough {k e n p : ℕ}
    (h : avoids n p (primorial (trialLevel k e)) (2^k/2)) :
    Rough (trialLevel k e) (n-p) := by
  intro d hd hdr
  have hmem : d ∈ (primorial (trialLevel k e)).primeFactors := by
    rw [primeFactors_primorial]
    exact Nat.mem_primesLE.mpr ⟨hdr,hd⟩
  exact h _ hd (hdr.trans (min_le_left _ _)) (Nat.mem_primeFactors.mp hmem).2.1

def TrialTarget (k n R : ℕ) : Prop :=
  let N : ℕ := 2^k
  let d := k/3
  ∃ p : ℕ → ℕ, (∀ i < d, 5 ≤ p i ∧ p i < N/2 ∧ Nat.Prime (p i) ∧ Rough R (n-p i)) ∧
    let C := fun f : ℕ → ℕ => (∑ i ∈ Finset.range d,
      if f i = 0 then 0 else if f i = 1 then p i else n-p i) % n
    ∀ f g : ℕ → ℕ, (∀ i < d, f i < 3 ∧ g i < 3) → (∃ i < d, f i ≠ g i) →
      k ≤ Nat.dist (C f) (C g) ∧ Nat.dist (C f) (C g) + k ≤ n

theorem pointwise_trial (e : ℕ) :
    ∃ K : ℕ, 2200 ≤ K ∧ ∀ k ≥ K, ∀ n : ℕ, 2^k ≤ n → n < 2*2^k → Even n →
      TrialTarget k n (trialLevel k e) ∧
      ∃ I : Finset ℕ, I.Nonempty ∧ len k < 1300*I.card*width k*(k+1)^2 ∧
        ∀ i ∈ I, FitsWindow k (tile k i) ∧
        2*limit k < (trial k n (tile k i) (trialLevel k e)).card := by
  obtain ⟨K,hK,hs⟩ := every_residue (2*e)
  refine ⟨K,hK,?_⟩
  intro k hk n hn hu he
  obtain ⟨m,_,_,_,_,hc,hne,hall⟩ := hs k hk n hn hu he _ (primorial_pos _) (primorial_size k e)
  refine ⟨?_,wins k m,hne,hc,?_⟩
  · obtain ⟨i,hi⟩ := hne
    obtain ⟨p,hp,hsep⟩ := (hall i hi).2.1
    refine ⟨p,?_,hsep⟩
    intro j hj
    obtain ⟨_,_,h5,hpN,hpr,hr⟩ := hp j hj
    exact ⟨h5,hpN,hpr,primorial_rough hr⟩
  · intro i hi
    obtain ⟨hf,_,hbig,havoid⟩ := hall i hi
    refine ⟨hf,hbig.trans_le (card_le_card ?_)⟩
    intro p hp
    obtain ⟨hpair,hpos⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Ico.mpr (by simpa using hpos),
      (mem_filter.mp hpair).2.2.1,primorial_rough (havoid p hp)⟩
#print axioms pointwise_trial

end GN53.Packets

