import Strong
namespace GN53.Slots
open Finset Packets Radial
open scoped Classical
set_option maxHeartbeats 1500000

-- The residue modulus can exceed the requested gap.
lemma modulus_gap {k d a m : ℕ} (hm : k ≤ m) {p : ℕ → ℕ} (hk : 2200 ≤ k) (hd : d ≤ k)
    (ha : 4*len k < a) (hp : ∀ i < d, p i ≤ 5*len k+1)
    (hr : ∀ i < d, p i % m = a % m)
    (hs : (∑ i ∈ range d, Nat.dist a (p i)) < len k) (hf : Affine p d) :
    Universal k d p := by
  obtain ⟨hD,hN,_⟩ := sizes hk
  have hu : 5*len k+1 ≤ 2^k := by
    have := Nat.mul_le_mul_right (len k) (show 16 ≤ 16*(k+1) by omega)
    omega
  apply close (fun i hi => (hp i hi).trans hu)
  · have hh : (∑ i ∈ range d, Nat.dist 0 (p i)) ≤ d*(5*len k+1) := by
      refine (sum_le_sum (g:=fun _ => 5*len k+1) ?_).trans (by simp)
      intro i hi
      simpa [Nat.dist] using hp i (mem_range.mp hi)
    have hw := hh.trans (Nat.mul_le_mul_right _ hd)
    linarith only [hw,hN,hD,Nat.zero_le (k*len k)]
  intro c hc he
  simp only [shift,Nat.cast_zero,sub_zero]
  let C := ∑ i ∈ range d, c i
  by_cases hz : C = 0
  · have hne : (∑ i ∈ range d, c i*(p i:ℤ)) ≠ 0 := by
      intro h
      obtain ⟨i,hi,hc'⟩ := he
      exact hc' (hf c hc hz h i hi)
    have hdiv : (m:ℤ) ∣ ∑ i ∈ range d, c i*(p i:ℤ) := by
      have h : (∑ i ∈ range d, c i*(p i:ℤ)) ≡ C*a [ZMOD (m:ℤ)] := by
        unfold C
        rw [sum_mul]
        refine Int.ModEq.sum fun i hi => Int.ModEq.mul_left _ ?_
        exact Int.natCast_modEq_iff.mpr (hr i (mem_range.mp hi))
      rw [hz,zero_mul,Int.modEq_zero_iff_dvd] at h
      exact h
    refine le_trans (show (k:ℤ) ≤ m by exact_mod_cast hm) ?_
    exact Int.le_of_dvd (abs_pos.mpr hne) (by
      rcases le_total 0 (∑ i ∈ range d, c i*(p i:ℤ)) with h|h
      · rwa [abs_of_nonneg h]
      · rwa [abs_of_nonpos h,dvd_neg])
  have hbig : (a:ℤ) ≤ |C*a| := by
    rw [abs_mul,Nat.abs_cast]
    exact le_mul_of_one_le_left (by positivity) (by rw [abs_eq_max_neg]; omega)
  have hsmall := bound_sub (x:=a) (p:=p) (k:=k) (b:=a) (by omega) hc
  simp only [shift,mul_sub,sum_sub_distrib,←sum_mul] at hsmall
  unfold C at hbig
  simp only [abs_eq_max_neg] at hsmall hbig ⊢
  omega


def Unified (k d m : ℕ) (A : Finset ℕ) : Prop :=
  ∃ a ∈ A, ∃ p : ℕ → ℕ, (∀ i < d, p i ∈ A ∧ p i % m = a % m) ∧
    (∑ i ∈ range d, Nat.dist a (p i)) < len k ∧ Universal k d p

lemma prime_mod {m p : ℕ} (hm : 0 < m) (hp : p.Prime) (hmp : m < p) :
    m.Coprime (p%m) := by
  rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm,←Nat.gcd_rec,Nat.gcd_comm]
  exact hp.coprime_iff_not_dvd.mpr (fun hd => hmp.not_ge (Nat.le_of_dvd hm hd))

theorem units_select {k d m : ℕ} {A : Finset ℕ}
    (hk : 2200 ≤ k) (hd : 1 ≤ d) (hu : d ≤ k)
    (hm : k ≤ m) (hm' : m ≤ 4*len k) (hs : InBand k A)
    (hp : ∀ x ∈ A, Nat.Prime x)
    (hc : m.totient*(3^d-1) < A.card) : Unified k d m A := by
  have hm0 : 0 < m := by omega
  have hf : ∀ x ∈ A, x%m ∈ (range m).filter (fun y => m.Coprime y) := by
    intro x hx
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hm0),
      prime_mod hm0 (hp x hx) (hm'.trans_lt (hs _ hx).1)⟩
  obtain ⟨v,_,hv⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (n:=3^d-1) hf hc
  let Q := A.filter fun x => x%m = v
  have hq : InBand k Q := fun x hx => hs x (mem_filter.mp hx).1
  have hbig : 3^d ≤ Q.card := by change 3^d-1 < Q.card at hv; omega
  have hD := (sizes hk).1
  obtain ⟨a,ha,p,hp',hdist,haff⟩ := cluster (by omega : 0 < len k) hd hq hbig
  have hr : ∀ i < d, p i % m = a % m :=
    fun i hi => (mem_filter.mp (hp' i hi)).2.trans (mem_filter.mp ha).2.symm
  exact ⟨a,(mem_filter.mp ha).1,p,fun i hi => ⟨(mem_filter.mp (hp' i hi)).1,hr i hi⟩,
    hdist,modulus_gap hm hk hu (hq _ ha).1 (fun i hi => (hq _ (hp' i hi)).2) hr hdist haff⟩
#print axioms units_select
end GN53.Slots
