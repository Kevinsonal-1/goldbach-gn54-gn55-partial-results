import Transfer8
namespace GN53.Packets
open Finset Radial
open scoped Classical
set_option maxHeartbeats 1200000

-- Adapted from the seventh-round sourced construction to retain output membership in A.
def SubSource (x t b B : ℕ) (A : Finset ℕ) : Prop :=
  ∃ p : ℕ → ℕ, (∀ i < t, p i ∈ A) ∧ b + 2*(∑ i ∈ range t, Nat.dist x (p i)) ≤ B ∧
  ∀ c : ℕ → ℤ, (∀ i < t, |c i| ≤ 2) → (∃ i < t, c i ≠ 0) →
    (b:ℤ) ≤ |∑ i ∈ range t, c i * shift x (p i)|

theorem subsourced {k n x t b B L W : ℕ} (hb : 0 < b) (ht : 2 ≤ t)
    (hL : 2*t*W + b ≤ L) (hB : b + 2*t*(L+W) ≤ B)
    {A : Finset ℕ} (hs : A ⊆ band k n x L W)
    (hc : b * 3^(t-2) < A.card) : SubSource x t b B A := by
  have hmap : ∀ p ∈ A, p%b ∈ range b :=
    fun _ _ => mem_range.mpr (Nat.mod_lt _ hb)
  obtain ⟨v,_,hv⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to (n:=3^(t-2)) hmap
    (by rw [card_range]; exact hc)
  obtain ⟨p,hp,ha⟩ := tree (t-2) _ hv
  rw [Nat.sub_add_cancel ht] at hp ha
  have hp' : ∀ i<t, p i ∈ pairs k n ∧ (x+L ≤ p i ∧ p i < x+L+W) ∧ p i % b = v := by
    intro i hi
    obtain ⟨h1,h2⟩ := mem_filter.mp (hp _ hi)
    exact ⟨(mem_filter.mp (hs h1)).1,(mem_filter.mp (hs h1)).2,h2⟩
  refine ⟨p,fun i hi => (mem_filter.mp (hp i hi)).1,?_,?_⟩
  · have hh : (∑ i ∈ range t, Nat.dist x (p i)) ≤ t*(L+W) := by
      refine (sum_le_sum (g:=fun _ => L+W) ?_).trans (by simp)
      intro i hi
      have := (hp' i (mem_range.mp hi)).2.1
      rw [Nat.dist_eq_sub_of_le (by omega : x ≤ p i)]
      omega
    rw [mul_assoc] at hB
    omega
  intro c hc he
  let C := ∑ i ∈ range t, c i
  by_cases hz : C = 0
  · have h0 : (∑ i ∈ range t, c i * shift x (p i)) =
        ∑ i ∈ range t, c i * (p i:ℤ) := by
      unfold shift
      simp only [mul_sub,sum_sub_distrib,← sum_mul]
      unfold C at hz
      rw [hz,zero_mul,sub_zero]
    rw [h0]
    have hne : (∑ i ∈ range t, c i*(p i:ℤ)) ≠ 0 := by
      intro h
      obtain ⟨i,hi,hc'⟩ := he
      exact hc' (ha c hc hz h i hi)
    have hd : (b:ℤ) ∣ ∑ i ∈ range t, c i*(p i:ℤ) := by
      have h : (∑ i ∈ range t, c i*(p i:ℤ)) ≡ C*p 0 [ZMOD (b:ℤ)] := by
        unfold C
        rw [sum_mul]
        refine Int.ModEq.sum fun i hi => Int.ModEq.mul_left _ ?_
        exact Int.natCast_modEq_iff.mpr
          ((hp' i (mem_range.mp hi)).2.2.trans (hp' 0 (by omega)).2.2.symm)
      rw [hz,zero_mul,Int.modEq_zero_iff_dvd] at h
      exact h
    exact Int.le_of_dvd (abs_pos.mpr hne) (by
      rcases le_total 0 (∑ i ∈ range t, c i*(p i:ℤ)) with h|h
      · rwa [abs_of_nonneg h]
      · rwa [abs_of_nonpos h,dvd_neg])
  have hbig : (L:ℤ) ≤ |C*L| := by
    rw [abs_mul,Nat.abs_cast]
    exact le_mul_of_one_le_left (by positivity) (by rw [abs_eq_max_neg]; omega)
  have hsmall : |(∑ i ∈ range t, c i*shift x (p i)) - C*L| ≤ 2*(t:ℤ)*W := by
    unfold C
    rw [sum_mul,← sum_sub_distrib]
    refine le_trans (abs_sum_le_sum_abs _ _) ?_
    refine le_trans (sum_le_sum (g:=fun _ => 2*(W:ℤ)) ?_) (by simp; exact le_of_eq (by ring))
    intro i hi
    have := (hp' i (mem_range.mp hi)).2.1
    rw [← mul_sub,abs_mul]
    apply mul_le_mul (hc i (mem_range.mp hi)) _ (abs_nonneg _) (by decide)
    unfold shift
    rw [abs_eq_max_neg]
    omega
  have hl : 2*(t:ℤ)*W+b ≤ L := by exact_mod_cast hL
  simp only [abs_eq_max_neg] at hbig hsmall ⊢
  omega

def FullGap (k r : ℕ) (p : ℕ → ℕ) : Prop :=
  ∀ f g : ℕ → ℕ, (∀ i < k/3, f i < 3 ∧ g i < 3) → (∃ i < k/3, f i ≠ g i) →
    k ≤ Nat.dist (code r (k/3) p f) (code r (k/3) p g) ∧
    Nat.dist (code r (k/3) p f) (code r (k/3) p g) + k ≤ r

lemma universal_gap {k m r : ℕ} {p : ℕ → ℕ}
    (hr : 2^k ≤ r) (hp : Raw k m 0 (k/3) (2^k) p) : FullGap k r p := by
  have hb : ∀ i < k/3, p i ≤ r := by
    intro i hi
    have := mem_range.mp (mem_filter.mp (hp.1 i hi)).1
    omega
  apply bridge (lt_of_lt_of_le (by positivity) hr) hb
  intro c hh he z
  by_cases hz : z=0
  · simpa [hz,shift] using hp.2.2 c hh he
  have hsmall := bound hp hh
  simp only [shift,Nat.cast_zero,sub_zero] at hsmall
  have hbig : (r:ℤ) ≤ |(r:ℤ)*z| := by
    rw [abs_mul,Nat.abs_cast]
    exact le_mul_of_one_le_right (by positivity) (by rw [abs_eq_max_neg]; omega)
  simp only [abs_eq_max_neg] at hsmall hbig ⊢
  omega

def Medium (k n m q y p : ℕ) : Prop :=
  5 ≤ p ∧ p < 2^k/2 ∧ p.Prime ∧ (m-p).Prime ∧ ¬ (n-p).Prime ∧
  Rough y (n-p) ∧ avoids n p q (2^k/2) ∧
  ∃ d : ℕ, d.Prime ∧ d ∣ n-p ∧ y < d ∧ d^2 ≤ n-p ∧ ¬ d ∣ q ∧ ¬ (m ≡ n [MOD d])

lemma forced_window {k n m q y L : ℕ} (hk : 2200 ≤ k)
    (hn : 2^k ≤ n) (hu : n < 2*2^k) (hm : 2^k ≤ m) (hf : ¬target k n)
    (hL : FitsWindow k L) (hc : 2*limit k < (band k m 0 L (width k)).card)
    (ha : ∀ p ∈ band k m 0 L (width k), Rough y (n-p) ∧ avoids n p q (2^k/2)) :
    ∃ A : Finset ℕ, limit k < A.card ∧
      (∀ p ∈ A, L ≤ p ∧ p < L+width k ∧ Medium k n m q y p) ∧
      ∃ p : ℕ → ℕ, (∀ i < k/3, p i ∈ A) ∧ ∀ r ≥ 2^k, FullGap k r p := by
  let B := band k m 0 L (width k)
  let G := band k n 0 L (width k)
  let A := B \ G
  have hg : G.card ≤ limit k := le_of_not_gt fun h =>
    hf (original (inside_band (by omega) hn hL.1 hL.2 h))
  have hle : B.card ≤ A.card + G.card := by
    have hsub : B ⊆ A ∪ G := by
      intro p hp
      by_cases h : p ∈ G
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hp,h⟩)
    exact (card_le_card hsub).trans (card_union_le _ _)
  change 2*limit k < B.card at hc
  have hcnt : limit k < A.card := by omega
  have hass : A ⊆ B := sdiff_subset
  obtain ⟨p,hp,hs,hsep⟩ := subsourced (by omega : 0 < k) (by omega : 2 ≤ k/3)
    hL.1 hL.2 hass hcnt
  refine ⟨A,hcnt,?_,p,hp,fun _ hr => universal_gap (m:=m) hr
    ⟨fun i hi => (mem_filter.mp (hass (hp i hi))).1,by omega,hsep⟩⟩
  intro u hu'
  obtain ⟨hb,hg'⟩ := mem_sdiff.mp hu'
  obtain ⟨hr,hav⟩ := ha _ hb
  obtain ⟨hpair,hspan⟩ := mem_filter.mp hb
  obtain ⟨hpr,h5,hprime,hmp⟩ := mem_filter.mp hpair
  have hpN := mem_range.mp hpr
  have hnp : ¬(n-u).Prime := fun h =>
    hg' (mem_filter.mpr ⟨mem_filter.mpr ⟨hpr,h5,hprime,h⟩,hspan⟩)
  have hN : 16 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ k)
  let d := (n-u).minFac
  have hdp : d.Prime := Nat.minFac_prime (by omega)
  have hdd : d ∣ n-u := Nat.minFac_dvd _
  have hd2 : d^2 ≤ n-u := Nat.minFac_sq_le_self (by omega) hnp
  have hdh : d ≤ 2^k/2 := by
    by_contra! hh
    have : 8 ≤ d := by omega
    nlinarith only [hd2,show n-u < 4*d by omega,this]
  have hno : ¬ d ∣ q := fun h => hav _ hdp hdh h hdd
  refine ⟨by simpa using hspan.1,by simpa using hspan.2,h5,hpN,hprime,hmp,hnp,hr,hav,
    d,hdp,hdd,lt_of_not_ge (fun h => hr _ hdp h hdd),hd2,hno,?_⟩
  intro hm'
  have he' : m-u ≡ n-u [MOD d] := Nat.ModEq.sub_right (by omega) (by omega) hm'
  have := (Nat.prime_dvd_prime_iff_eq hdp hmp).mp
    ((he'.dvd_iff (dvd_refl d)).mpr hdd)
  omega

#print axioms forced_window

theorem forced_packets (e : ℕ) :
    ∃ K : ℕ, 2200 ≤ K ∧ ∀ k ≥ K, ∀ n : ℕ, 2^k ≤ n → n < 2*2^k → Even n →
      ¬target k n → ∀ q : ℕ, 0 < q → q ≤ (k+1)^e →
      ∃ m : ℕ, 2^k ≤ m ∧ m < 2*2^k ∧ Even m ∧ m ≠ n ∧
        m ≡ n [MOD q * primorial (trialLevel k e)] ∧
        len k < 1300*(wins k m).card*width k*(k+1)^2 ∧ (wins k m).Nonempty ∧
        ∀ i ∈ wins k m, FitsWindow k (tile k i) ∧
          ∃ A : Finset ℕ, limit k < A.card ∧
            (∀ p ∈ A, tile k i ≤ p ∧ p < tile k i+width k ∧ Medium k n m q (trialLevel k e) p) ∧
            ∃ p : ℕ → ℕ, (∀ j < k/3, p j ∈ A) ∧ ∀ r ≥ 2^k, FullGap k r p := by
  obtain ⟨K,hK,hs⟩ := every_residue (e+2*e)
  refine ⟨K,hK,?_⟩
  intro k hk n hn hu he hf q hq hb
  let Q := q * primorial (trialLevel k e)
  have hQ : Q ≤ (k+1)^(e+2*e) := by
    rw [pow_add]
    exact Nat.mul_le_mul hb (primorial_size k e)
  obtain ⟨m,hm,hmu,hme,hmod,hcnt,hne,hall⟩ :=
    hs k hk n hn hu he Q (Nat.mul_pos hq (primorial_pos _)) hQ
  have hne' : m ≠ n := by
    rintro rfl
    obtain ⟨i,hi⟩ := hne
    exact hf (usable (hK.trans hk) hm hi).2.2
  refine ⟨m,hm,hmu,hme,hne',hmod,hcnt,hne,?_⟩
  intro i hi
  obtain ⟨hL,_,hc,ha⟩ := hall i hi
  refine ⟨hL,forced_window (hK.trans hk) hn hu hm hf hL hc ?_⟩
  intro p hp
  have h := ha p hp
  exact ⟨primorial_rough (fun d hd hN hd' => h d hd hN (dvd_mul_of_dvd_right hd' q)),
    fun d hd hN hd' => h d hd hN (dvd_mul_of_dvd_left hd' _)⟩

#print axioms forced_packets
end GN53.Packets
