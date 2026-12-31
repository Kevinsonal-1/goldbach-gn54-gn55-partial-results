import Shift9
namespace GN53.Packets
open Finset Filter Radial
open Barycenter.BV (P5)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
theorem wide_gap {k L : ℕ} {A : Finset ℕ} (hk : 2200 ≤ k) (hf : 2*(k/3)*wide k+k ≤ L ∧ k+2*(k/3)*(L+wide k) ≤ 2^k)
    (hs : ∀ u ∈ A, L ≤ u ∧ u < L+wide k) (hc : limit k < A.card) :
    ∃ p : ℕ → ℕ, (∀ i < k/3, p i ∈ A) ∧ ∀ r ≥ 2^k, FullGap k r p := by
  obtain ⟨p,hp,hb,hsep⟩ := subsourced (x:=0) (by omega : 0 < k)
    (by omega : 2 ≤ k/3) hf.1 hf.2 (A:=A) (by simpa using hs) hc
  refine ⟨p,hp,?_⟩
  intro r hr
  have hb' : ∀ i < k/3, p i ≤ r := by
    intro i hi
    have h := (hs _ (hp i hi)).2
    have hc' := Nat.le_mul_of_pos_left (L+wide k) (show 0 < 2*(k/3) by omega)
    have := hf.2
    omega
  apply bridge (lt_of_lt_of_le (by positivity) hr) hb'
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

lemma exact_one {n p : ℕ} (h : 1<n-p) : order n p = 1 ↔ (n-p).Prime := by
  constructor
  · intro he
    obtain ⟨a,ha⟩ := List.length_eq_one_iff.mp he
    have hp : a.Prime := Nat.prime_of_mem_primeFactorsList
      (n:=n-p) (by rw [ha]; simp)
    have hh := Nat.prod_primeFactorsList (show n-p ≠ 0 by omega)
    rw [ha,List.prod_singleton] at hh
    exact hh ▸ hp
  intro hp
  rw [order,Nat.primeFactorsList_prime hp]
  rfl

def Blocked (k n t p : ℕ) : Prop :=
  5 ≤ p ∧ p < 2^k/2 ∧ p.Prime ∧ ¬(n-p).Prime ∧ order n p = t ∧
  Rough (sieveLevel k) (n-p) ∧
  ∃ a b : ℕ, a.Prime ∧ sieveLevel k < a ∧ a ≤ b ∧ n-p = a*b ∧
    b.primeFactorsList.length + 1 = t ∧ Rough (sieveLevel k) b

lemma blocked {k n p t : ℕ} (h₁ : 5 ≤ p) (h₂ : p < 2^k/2)
    (h : P5 n (sieveLevel k) p) (ht : order n p = t) (hmin : 2 ≤ t) : Blocked k n t p := by
  obtain ⟨hpr,hgt,hr,_⟩ := h
  have hnp : ¬(n-p).Prime := fun hn => (show order n p ≠ 1 by omega) ((exact_one hgt).mpr hn)
  let a := (n-p).minFac
  let b := (n-p)/a
  have hpa : a.Prime := Nat.minFac_prime (by omega)
  have hda : a ∣ n-p := Nat.minFac_dvd _
  have hab : a*b = n-p := Nat.mul_div_cancel' hda
  have ha : a ≤ b := by
    apply le_of_mul_le_mul_left _ hpa.pos
    rw [hab,← sq]
    exact Nat.minFac_sq_le_self (by omega) hnp
  refine ⟨h₁,h₂,hpr,hnp,ht,hr,a,b,hpa,lt_of_not_ge (fun hle => hr a hpa hle hda),
    ha,hab.symm,?_,?_⟩
  · unfold order at ht
    have he := Nat.primeFactorsList_add_two (n-p-2)
    rw [Nat.sub_add_cancel (show 2 ≤ n-p by omega)] at he
    rw [he,List.length_cons] at ht
    exact ht
  intro d hd hle hd'
  exact hr _ hd hle (hd'.trans (hab ▸ dvd_mul_left b a))

lemma coprime_shift {k n m p : ℕ} (hn : n < 2*2^k)
    (hp : ¬(n-p).Prime) (hpos : 0<n-p) (hq : (m-p).Prime) (hbig : 2^k < m-p) :
    (n-p).Coprime (m-p) := by
  apply Nat.Coprime.symm
  rw [hq.coprime_iff_not_dvd]
  rintro ⟨u,hu⟩
  have h₁ : 2 ≤ u := by
    by_contra! h
    interval_cases u
    · simp at hu; omega
    · rw [mul_one] at hu
      exact hp (hu.symm ▸ hq)
  have := Nat.mul_le_mul_left (m-p) h₁
  omega

theorem forced_shifts :
    ∃ K : ℕ, 30000 ≤ K ∧ ∀ k ≥ K, ∀ n : ℕ, 2^k ≤ n → n < 2*2^k → Even n →
      ¬target k n →
      ∃ t ∈ Icc 2 5, ∃ L : ℕ, ∃ P : Finset ℕ, 32*(k+1)*limit k < P.card ∧
        (∀ p∈P, L ≤ p ∧ p < L+wide k ∧ Blocked k n t p) ∧
        2^k < 16*(k+1)*(shifts k P).card ∧
        ∀ m∈shifts k P, 2^k ≤ m ∧ m < 2*2^k ∧ Even m ∧ m ≠ n ∧ target k m ∧
          limit k < (overlap k P m).card ∧
          (∀ p∈overlap k P m, p∈P ∧ (m-p).Prime ∧ (n-p).Coprime (m-p)) ∧
          ∃ p : ℕ → ℕ, (∀ i<k/3, p i ∈ overlap k P m) ∧ ∀ r ≥ 2^k, FullGap k r p := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp long_supply
  refine ⟨max 30000 K,le_max_left _ _,?_⟩
  intro k hk n hn hu he hf
  obtain ⟨A,hA,hc⟩ := hK k (by omega) n hn hu he
  obtain ⟨t,ht,L,hL,hU,P,hP,hp⟩ := choose_stock (by omega) hA hc
  have hs : ∀ p ∈ P, L ≤ p ∧ p < L+wide k := fun p h => ⟨(hp p h).1,(hp p h).2.1⟩
  have ht' : 2 ≤ t := by
    obtain ⟨h,_⟩ := mem_Icc.mp ht
    by_contra! h'
    have h1 : t=1 := by omega
    have hcnt := (Nat.le_mul_of_pos_left (limit k) (by positivity : 0 < 32*(k+1))).trans_lt hP
    obtain ⟨p,hpp,hgap⟩ := wide_gap (by omega : 2200 ≤ k) ⟨hL,hU⟩ hs hcnt
    apply hf
    refine ⟨p,?_,hgap n hn⟩
    intro i hi
    obtain ⟨_,_,h5,hN,_,hpr,ho⟩ := hp _ (hpp i hi)
    exact ⟨h5,hN,hpr.1,(exact_one hpr.2.1).mp (ho.trans h1)⟩
  have hb : ∀ p∈P, Blocked k n t p := by
    intro p h
    obtain ⟨_,_,h5,hN,_,hpr,ho⟩ := hp _ h
    exact blocked h5 hN hpr ho ht'
  refine ⟨t,mem_Icc.mpr ⟨ht',(mem_Icc.mp ht).2⟩,L,P,hP,fun p h =>
    ⟨(hs p h).1,(hs p h).2,hb p h⟩,popular (by omega) hP (fun p h => (hp p h).2.2.2.2.1),?_⟩
  intro m hm
  obtain ⟨hmu,hcount⟩ := mem_filter.mp hm
  have hq : ∀ p∈overlap k P m, p∈P ∧ (m-p).Prime ∧ 2^k < m-p := by
    intro p h
    obtain ⟨hp',h'⟩ := mem_filter.mp h
    exact ⟨hp',(mem_filter.mp (mem_filter.mp h').1).2⟩
  obtain ⟨u,hu'⟩ := card_pos.mp ((Nat.zero_le _).trans_lt hcount)
  obtain ⟨huP,hprime,hbig⟩ := hq _ hu'
  obtain ⟨h5,hN,_,hbad,_⟩ := hb _ huP
  have hml : 2^k ≤ m := by omega
  have hmne : m ≠ n := by rintro rfl; contradiction
  have hme : Even m := by
    have hodd := ((hb _ huP).2.2.1.odd_of_ne_two (by omega)).add_odd
      (hprime.odd_of_ne_two (by omega))
    rwa [Nat.add_sub_of_le (by omega : u ≤ m)] at hodd
  obtain ⟨p,hpp,hgap⟩ := wide_gap (by omega : 2200 ≤ k) ⟨hL,hU⟩
    (fun p h => hs p (hq p h).1) hcount
  refine ⟨hml,mem_range.mp hmu,hme,hmne,⟨p,?_,hgap m hml⟩,hcount,?_,p,hpp,hgap⟩
  · intro i hi
    obtain ⟨h,hp',_⟩ := hq _ (hpp i hi)
    obtain ⟨h5',hN',hpr,_⟩ := hb _ h
    exact ⟨h5',hN',hpr,hp'⟩
  intro p h
  obtain ⟨h,hpr,hbig'⟩ := hq p h
  obtain ⟨_,hN',_,hbad',_⟩ := hb _ h
  exact ⟨h,hpr,coprime_shift hu hbad' (by omega) hpr hbig'⟩
#print axioms blocked
#print axioms forced_shifts
end
end GN53.Packets
