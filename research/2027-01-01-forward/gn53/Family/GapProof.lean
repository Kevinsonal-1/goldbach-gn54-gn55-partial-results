import AffineHits
/- Weighted difference criterion, adapting the circle method of the local
   GN53 Core9 file to any digits from zero to B, including composite B+1. -/
namespace GN53.General
open Finset
noncomputable section
set_option maxHeartbeats 1000000

lemma bounded_sum {B d : ℕ} {c y : ℕ → ℤ} {u : ℕ → ℕ}
    (hc : ∀ i < d, |c i| ≤ (B:ℤ)) (hy : ∀ i < d, |y i| ≤ (u i:ℤ)) :
    |∑ i ∈ range d, c i * y i| ≤ ((B * ∑ i ∈ range d, u i:ℕ):ℤ) := by
  push_cast
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  rw [abs_mul]
  exact mul_le_mul (hc i (mem_range.mp hi)) (hy i (mem_range.mp hi)) (abs_nonneg _) (by positivity)

lemma domination {B d : ℕ} {c : ℕ → ℤ} {y u : ℕ → ℕ}
    (hc : ∀ i < d, |c i| ≤ (B:ℤ))
    (hy : ∀ i < d, B * ∑ j ∈ range i, u j < y i ∧ y i ≤ u i)
    (hz : ∑ i ∈ range d, c i * y i = 0) : ∀ i < d, c i = 0 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ] at hz
    have hcd : ∀ i < d, |c i| ≤ (B:ℤ) := fun i hi => hc i (by omega)
    have hh := bounded_sum (y:=fun i => (y i : ℤ)) (u:=u) hcd
      (fun i hi => by simpa using (hy i (by omega)).2)
    rw [eq_neg_of_add_eq_zero_left hz,abs_neg,abs_mul,Int.abs_natCast] at hh
    have hzero : c d = 0 := by
      by_contra hn
      have hg := mul_le_mul_of_nonneg_right (show 1 ≤ |c d| from abs_pos.mpr hn)
        (show (0:ℤ) ≤ y d by positivity)
      have := (hy d (by omega)).1
      omega
    rw [hzero,zero_mul,add_zero] at hz
    intro i hi
    by_cases he : i = d
    · rwa [he]
    · exact ih hcd (fun j hj => hy j (by omega)) hz i (by omega)

lemma largemul {v z : ℤ} (hz : z ≠ 0) (hv : 0 ≤ v) : v ≤ |z*v| := by
  rw [abs_mul,abs_of_nonneg hv]
  simpa using mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ |z| from abs_pos.mpr hz) hv

theorem gap {P : ℕ} [Fact (Nat.Prime P)] {B d k X a : ℕ}
    {x u R : ℕ → ℕ} {s : ZMod P × ZMod P}
    (hx : ∀ i < d, x i ≤ 2*X ∧ x i % k = a % k ∧ |(x i:ℤ)-a| ≤ (R i:ℤ))
    (hr : B * ∑ i ∈ range d, R i + k ≤ a)
    (hy : ∀ i < d, B * ∑ j ∈ range i, u j < (ev s (x i)).val ∧ (ev s (x i)).val ≤ u i)
    (hp : B * ∑ i ∈ range d, u i < P)
    (c : ℕ → ℤ) (hc : ∀ i < d, |c i| ≤ (B:ℤ)) (hn : ∃ i < d, c i ≠ 0)
    (r : ℕ) (hr0 : B*(d*(2*X))+k ≤ r) (z : ℤ) :
    (k:ℤ) ≤ |∑ i ∈ range d, c i * x i + z * r| := by
  let S := ∑ i ∈ range d, c i * x i
  by_cases hz : z = 0
  · rw [hz,zero_mul,add_zero]
    change (k:ℤ) ≤ |S|
    let t := ∑ i ∈ range d, c i
    have he : ∑ i ∈ range d, c i * ((x i:ℤ)-a) = S - t*a := by
      simp [S,t,mul_sub,sum_sub_distrib,sum_mul]
    by_cases ht : t = 0
    · rw [ht,zero_mul,sub_zero] at he
      have hk : (k:ℤ) ∣ S := by
        rw [← he]
        refine dvd_sum fun i hi => dvd_mul_of_dvd_right ?_ _
        exact Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr (hx i (mem_range.mp hi)).2.1.symm)
      have hne : S ≠ 0 := by
        intro h0
        let y := fun i => (ev s (x i)).val
        have hd : (P:ℤ) ∣ ∑ i ∈ range d, c i * y i := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          calc
            _ = s.1 * (S : ZMod P) + s.2 * (t : ZMod P) := by
              simp only [S,t,y,Int.cast_sum,Int.cast_mul,Int.cast_natCast,
                ZMod.natCast_zmod_val,ev,mul_sum,← sum_add_distrib]
              exact sum_congr rfl (fun i _ => by ring)
            _ = 0 := by rw [h0,ht]; simp
        have h1 := bounded_sum (y:=fun i => (y i:ℤ)) (u:=u) hc
          (fun i hi => by rw [Int.abs_natCast]; exact Int.ofNat_le.mpr (hy i hi).2)
        have h2 := Int.eq_zero_of_abs_lt_dvd hd (h1.trans_lt (by exact_mod_cast hp))
        obtain ⟨i,hi,hni⟩ := hn
        exact hni (domination hc hy h2 i hi)
      exact Int.le_of_dvd (abs_pos.mpr hne) (by
        rcases le_total 0 S with h|h
        · rwa [abs_of_nonneg h]
        · rwa [abs_of_nonpos h,dvd_neg])
    · have h1 := bounded_sum (y:=fun i => (x i:ℤ)-a) (u:=R) hc (fun i hi => (hx i hi).2.2)
      rw [he] at h1
      have h2 := largemul ht (show (0:ℤ) ≤ a by positivity)
      simp only [abs_eq_max_neg] at h1 h2 ⊢
      omega
  · have h1 := bounded_sum (y:=fun i => (x i:ℤ)) (u:=fun _ => 2*X) hc
      (fun i hi => by rw [Int.abs_natCast]; exact Int.ofNat_le.mpr (hx i hi).1)
    simp only [sum_const,card_range,smul_eq_mul] at h1
    have h2 := largemul hz (show (0:ℤ) ≤ r by positivity)
    simp only [abs_eq_max_neg] at h1 h2 ⊢
    omega

#print axioms gap
end
end GN53.General
