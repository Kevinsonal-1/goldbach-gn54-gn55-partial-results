import Base8
import Singular
/- Based on ../knapsack/eighth/Base8.lean lines 4644–4767, including the
   private finite reindexing and signed-sum helpers. See Base8 for full
   credits (Goldbach.EstermannAlmostAllPolylog, DFQDZZ PR #316 and CRT
   inputs by XianWu18 and wzhxzkk, Apache-2.0).
   New: retain all positive Euler factors supported on a small divisor u. -/
namespace GN53.Slots
open Finset Conjectures.Goldbach.EstermannAlmostAllPolylog_aux GoldbachMajorArc
noncomputable section
set_option maxHeartbeats 1600000
private theorem coefficient_not_squarefree {q : ℕ} (n : ℕ) (hq : 0 < q)
    (hs : ¬ Squarefree q) : coefficient q n = 0 := by
  induction q using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => exact (hs squarefree_one).elim
  | prime_pow p k hp hk =>
    cases k with
    | zero => omega
    | succ k =>
      cases k with
      | zero => exact (hs (by simpa using hp.squarefree)).elim
      | succ j => exact coefficient_higher_power hp j n
  | coprime a b ha hb hab ia ib =>
    rw [coefficient_mul (by omega) (by omega) hab]
    by_cases h : Squarefree a
    · rw [ib (by omega) (fun h' => hs ((Nat.squarefree_mul hab).mpr ⟨h,h'⟩)), mul_zero]
    · rw [ia (by omega) h, zero_mul]

private theorem coefficient_prime_product (n : ℕ) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime) :
    coefficient (∏ p ∈ s, p) n = ((∏ p ∈ s, localCoefficient p n : ℝ) : ℂ) := by
  induction s using Finset.induction_on with
  | empty => simp [coefficient_one]
  | @insert p s hp ih =>
    have hprime := hs p (mem_insert_self _ _)
    have hs' : ∀ r ∈ s, r.Prime := fun r hr => hs r (mem_insert_of_mem hr)
    have hcop : p.Coprime (∏ r ∈ s, r) := Nat.coprime_prod_right_iff.mpr fun r hr =>
      (Nat.coprime_primes hprime (hs' r hr)).mpr fun he => hp (he ▸ hr)
    rw [prod_insert hp, prod_insert hp, coefficient_mul hprime.pos (prod_pos fun r hr => (hs' r hr).pos) hcop,
      coefficient_prime hprime, ih hs', Complex.ofReal_mul]

private theorem reindex_denominators (Q n : ℕ) (W : ℕ → ℝ) (hcut : ∀ q, Q < q → W q = 0) :
    (∑ q ∈ Icc 1 Q, (coefficient q n).re * W q) =
    ∑ t ∈ ((range (Q + 1)).filter Nat.Prime).powerset, (∏ p ∈ t, localCoefficient p n) * W (∏ p ∈ t, p) := by
  classical
  let P := (range (Q + 1)).filter Nat.Prime
  have hprime {t : Finset ℕ} (ht : t ∈ P.powerset) : ∀ p ∈ t, p.Prime :=
    fun p hp => (mem_filter.mp (mem_powerset.mp ht hp)).2
  symm
  apply sum_bij_ne_zero (fun t _ _ => ∏ p ∈ t, p)
  · intro t ht hnz
    exact mem_Icc.mpr ⟨prod_pos fun p hp => (hprime ht p hp).pos, le_of_not_gt fun h => hnz (by rw [hcut _ h, mul_zero])⟩
  · intro s hs _ t ht _ he
    exact (Nat.primeFactors_prod (hprime hs)).symm.trans ((congrArg Nat.primeFactors he).trans (Nat.primeFactors_prod (hprime ht)))
  · intro q hq hnz
    have hq' := mem_Icc.mp hq
    have hsq : Squarefree q := by
      by_contra hh
      exact hnz (by rw [coefficient_not_squarefree n hq'.1 hh]; simp)
    have hprod := Nat.prod_primeFactors_of_squarefree hsq
    have hsub : q.primeFactors ∈ P.powerset := by
      apply mem_powerset.mpr
      intro p hp
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_of_mem_primeFactors hp).trans hq'.2)),
        Nat.prime_of_mem_primeFactors hp⟩
    have hc := coefficient_prime_product n q.primeFactors (hprime hsub)
    rw [hprod] at hc
    exact ⟨q.primeFactors, hsub, fun hh => hnz (by rw [hprod] at hh; simpa only [hc, Complex.ofReal_re] using hh), hprod⟩
  · intro t ht _
    rw [coefficient_prime_product n t (hprime ht), Complex.ofReal_re]

private theorem signed_powerset_floor (n : ℕ) (W : ℕ → ℝ) (hnonneg : ∀ k, 0 ≤ W k)
    (hmono : ∀ i j, 0 < i → i ≤ j → W j ≤ W i)
    (B G : Finset ℕ) (hB : ∀ p ∈ B, (p.Prime ∧ 2 < p) ∧ ¬ p ∣ n)
    (hG : ∀ p ∈ G, p.Prime ∧ p ∣ n) (d : ℕ) (hd : 0 < d) :
    W d / 3 ≤ ∑ t ∈ (G ∪ B).powerset,
      (∏ p ∈ t, localCoefficient p n) * W (d * ∏ p ∈ t, p) := by
  classical
  induction G using Finset.induction_on generalizing d with
  | empty =>
    rw [empty_union]
    apply (negative_factors_lower (fun p hp => (hB p hp).1) W hnonneg hmono hd).trans
    apply le_of_eq
    apply sum_congr rfl
    intro t ht
    congr 1
    apply prod_congr rfl
    intro p hp
    simp [localCoefficient, badFactor, (hB p (mem_powerset.mp ht hp)).2]
  | @insert p G hp ih =>
    have hp' := hG p (mem_insert_self _ _)
    have hG' : ∀ r ∈ G, r.Prime ∧ r ∣ n := fun r hr => hG _ (mem_insert_of_mem hr)
    have hpB : p ∉ B := fun h => (hB p h).2 hp'.2
    have hpGB : p ∉ G ∪ B := by simp [hp, hpB]
    have hsign : 0 ≤ localCoefficient p n := by
      have h : (1 : ℝ) < p := by exact_mod_cast hp'.1.one_lt
      simp [localCoefficient, hp'.2, le_of_lt h]
    rw [insert_union, sum_powerset_insert hpGB]
    have hsecond : 0 ≤ ∑ t ∈ (G ∪ B).powerset, (∏ r ∈ insert p t, localCoefficient r n) *
        W (d * ∏ r ∈ insert p t, r) := by
      calc
        0 ≤ localCoefficient p n * (∑ t ∈ (G ∪ B).powerset, (∏ r ∈ t, localCoefficient r n) *
            W (d * p * ∏ r ∈ t, r)) :=
          mul_nonneg hsign ((div_nonneg (hnonneg _) (by norm_num)).trans (ih hG' _ (Nat.mul_pos hd hp'.1.pos)))
        _ = _ := by
          rw [mul_sum]
          apply sum_congr rfl
          intro t ht
          have hpt : p ∉ t := fun h => hpGB (mem_powerset.mp ht h)
          rw [prod_insert hpt, prod_insert hpt, ← mul_assoc d, mul_assoc (localCoefficient p n)]
    linarith [ih hG' d hd]

def density (u : ℕ) : ℝ := (u:ℝ) / u.totient

lemma one_le_density {u : ℕ} (hu : 0 < u) : 1 ≤ density u := by
  have h := Nat.totient_pos.mpr hu
  rw [density,le_div_iff₀ (by positivity),one_mul]
  exact_mod_cast Nat.totient_le u

lemma density_prod {u n : ℕ} (hu : 0<u) (hd : u ∣ n) :
    density u = ∏ p ∈ u.primeFactors, (1+localCoefficient p n) := by
  have ht := Nat.totient_pos.mpr hu
  rw [density,div_eq_iff (by positivity),phi_real]
  rw [mul_left_comm,←prod_mul_distrib]
  have h : ∀ p ∈ u.primeFactors, (1+localCoefficient p n)*(1-1/(p:ℝ)) = 1 := by
    intro p hp
    obtain ⟨hpr,hp',_⟩ := Nat.mem_primeFactors.mp hp
    have hp1 : 1 < (p:ℝ) := by exact_mod_cast hpr.one_lt
    rw [localCoefficient,ite_eq_left (dvd_trans hp' hd)]
    field_simp
    ring
  rw [prod_eq_one h,mul_one]

private theorem keep_factors (n : ℕ) (W : ℕ → ℝ) (hnonneg : ∀ k, 0 ≤ W k)
    (hmono : ∀ i j, 0 < i → i ≤ j → W j ≤ W i)
    (B G J : Finset ℕ) (hB : ∀ p ∈ B, (p.Prime ∧ 2 < p) ∧ ¬ p ∣ n)
    (hG : ∀ p ∈ G, p.Prime ∧ p ∣ n) (hJ : ∀ p ∈ J, p.Prime ∧ p ∣ n)
    (dis : Disjoint J G) (d : ℕ) (hd : 0 < d) :
    (∏ p ∈ J, (1+localCoefficient p n)) * (W (d * ∏ p ∈ J, p) / 3) ≤
      ∑ t ∈ (J ∪ (G ∪ B)).powerset,
        (∏ p ∈ t, localCoefficient p n) * W (d * ∏ p ∈ t, p) := by
  induction J using Finset.induction_on generalizing d with
  | empty =>
    simpa using signed_powerset_floor n W hnonneg hmono B G hB hG d hd
  | @insert p J hp ih =>
    obtain ⟨hpr,hpn⟩ := hJ p (mem_insert_self _ _)
    have hJ' : ∀ r ∈ J, r.Prime ∧ r ∣ n := fun r hr => hJ _ (mem_insert_of_mem hr)
    obtain ⟨hpg,dis'⟩ := disjoint_insert_left.mp dis
    have hpb : p ∉ B := fun h => (hB p h).2 hpn
    have hne : p ∉ J ∪ (G ∪ B) := by simp [hp,hpg,hpb]
    have hs : 0 ≤ localCoefficient p n := by
      have h : 1 < (p:ℝ) := by exact_mod_cast hpr.one_lt
      simp [localCoefficient,hpn,le_of_lt h]
    have hs' : 0 ≤ ∏ r ∈ J, (1+localCoefficient r n) := by
      refine prod_nonneg ?_
      intro r hr
      have h : 1 < (r:ℝ) := by exact_mod_cast (hJ' r hr).1.one_lt
      rw [localCoefficient,ite_eq_left (hJ' r hr).2]
      positivity
    have hp0 : 0 < d * ∏ r ∈ J, r :=
      Nat.mul_pos hd (prod_pos fun r hr => (hJ' r hr).1.pos)
    have h1 := (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (hmono _ (d*p*∏ r ∈ J, r) hp0
        (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hpr.pos))) (by norm_num : (0:ℝ) ≤ 3))
      hs').trans (ih hJ' dis' d hd)
    have h2 := mul_le_mul_of_nonneg_left (ih hJ' dis' (d*p) (Nat.mul_pos hd hpr.pos)) hs
    rw [insert_union,sum_powerset_insert hne,prod_insert hp,prod_insert hp,←mul_assoc d]
    have h3 : ∑ t ∈ (J ∪ (G ∪ B)).powerset, (∏ r ∈ insert p t, localCoefficient r n) *
        W (d * ∏ r ∈ insert p t, r) =
        localCoefficient p n * (∑ t ∈ (J ∪ (G ∪ B)).powerset, (∏ r ∈ t, localCoefficient r n) *
            W (d * p * ∏ r ∈ t, r)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro t ht
      have hpt : p ∉ t := fun h => hne (mem_powerset.mp ht h)
      rw [prod_insert hpt, prod_insert hpt, ← mul_assoc d, mul_assoc (localCoefficient p n)]
    rw [h3]
    linarith only [h1,h2]

theorem divisor_floor {Q n u : ℕ} (hn : Even n) (hu : 0<u) (hd : u ∣ n) (hq : u ≤ Q)
    (W : ℕ → ℝ) (hnonneg : ∀ k, 0 ≤ W k)
    (hmono : ∀ i j, 0 < i → i ≤ j → W j ≤ W i) (hcut : ∀ q, Q < q → W q = 0) :
    density u * (W u / 3) ≤ ∑ q ∈ Icc 1 Q, (coefficient q n).re * W q := by
  classical
  let P := (range (Q+1)).filter Nat.Prime
  let G := P.filter (fun p => p ∣ n)
  let B := P.filter (fun p => ¬ p ∣ n)
  have hGB : G ∪ B = P := by ext p; simp [G, B]; tauto
  have hB (p : ℕ) (hp : p ∈ B) : (p.Prime ∧ 2 < p) ∧ ¬ p ∣ n := by
    have hp' := (mem_filter.mp hp)
    have hpr := (mem_filter.mp hp'.1).2
    have hne : p ≠ 2 := fun e => hp'.2 (e ▸ even_iff_two_dvd.mp hn)
    exact ⟨⟨hpr, lt_of_le_of_ne hpr.two_le (Ne.symm hne)⟩, hp'.2⟩
  have hG (p : ℕ) (hp : p ∈ G) : p.Prime ∧ p ∣ n :=
    ⟨(mem_filter.mp (mem_filter.mp hp).1).2,(mem_filter.mp hp).2⟩
  let J := u.primeFactors
  have hJ (p : ℕ) (hp : p ∈ J) : p.Prime ∧ p ∣ n :=
    ⟨Nat.prime_of_mem_primeFactors hp,dvd_trans (Nat.mem_primeFactors.mp hp).2.1 hd⟩
  have hsub : J ⊆ G := by
    intro p hp
    have hle := (Nat.le_of_dvd hu (Nat.mem_primeFactors.mp hp).2.1).trans hq
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),(hJ p hp).1⟩,(hJ p hp).2⟩
  have h := keep_factors n W hnonneg hmono B (G \ J) J hB
    (fun p hp => hG p (mem_sdiff.mp hp).1) hJ
    (disjoint_left.mpr fun _ hp hh => (mem_sdiff.mp hh).2 hp) 1 zero_lt_one
  have he : J ∪ ((G \ J) ∪ B) = P := by
    rw [←union_assoc,union_sdiff_of_subset hsub,hGB]
  rw [he,one_mul,←density_prod hu hd] at h
  simp only [one_mul] at h
  rw [reindex_denominators Q n W hcut]
  have hpos : 0 < ∏ p ∈ J, p := prod_pos fun p hp => (hJ p hp).1.pos
  exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (hmono _ u hpos (Nat.le_of_dvd hu (Nat.prod_primeFactors_dvd u))) (by norm_num))
    (zero_le_one.trans (one_le_density hu))).trans h

#print axioms divisor_floor
end
end GN53.Slots


