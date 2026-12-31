import Tree11
import Joint9
-- Gap calculation adapted from ninth/Core9.subsourced and ninth/Joint9.wide_gap.
namespace GN53.Packets.Fresh
open Finset Radial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

lemma certify {x t b B L W : ℕ} (ht : 2 ≤ t)
    (hL : 2*t*W + b ≤ L) (hB : b + 2*t*(L+W) ≤ B)
    {v : ℕ} {p : ℕ → ℕ} (ha : Affine p t)
    (hp' : ∀ i<t, (x+L ≤ p i ∧ p i < x+L+W) ∧ p i % b = v) :
    b + 2*(∑ i ∈ range t, Nat.dist x (p i)) ≤ B ∧
    ∀ c : ℕ → ℤ, (∀ i < t, |c i| ≤ 2) → (∃ i < t, c i ≠ 0) →
      (b:ℤ) ≤ |∑ i ∈ range t, c i * shift x (p i)| := by
  constructor
  · have hh : (∑ i ∈ range t, Nat.dist x (p i)) ≤ t*(L+W) := by
      refine (sum_le_sum (g:=fun _ => L+W) ?_).trans (by simp)
      intro i hi
      have := (hp' i (mem_range.mp hi)).1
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
          ((hp' i (mem_range.mp hi)).2.trans (hp' 0 (by omega)).2.symm)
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
    have := (hp' i (mem_range.mp hi)).1
    rw [← mul_sub,abs_mul]
    apply mul_le_mul (hc i (mem_range.mp hi)) _ (abs_nonneg _) (by decide)
    unfold shift
    rw [abs_eq_max_neg]
    omega
  have hl : 2*(t:ℤ)*W+b ≤ L := by exact_mod_cast hL
  simp only [abs_eq_max_neg] at hbig hsmall ⊢
  omega


theorem mutual_gap {k L n v : ℕ} {A : Finset ℕ} (hk : 2200 ≤ k)
    (hf : 2*(k/3)*wide k+k ≤ L ∧ k+2*(k/3)*(L+wide k) ≤ 2^k)
    (hs : ∀ u ∈ A, (L ≤ u ∧ u < L+wide k) ∧ u%k=v) (hc : Pick n (k/3) A) :
    ∃ p : ℕ → ℕ, (∀ i < k/3, p i ∈ A) ∧ Mutual p (k/3) n ∧ ∀ r ≥ 2^k, FullGap k r p := by
  obtain ⟨p,hp,hmut,ha⟩ := hc
  obtain ⟨hb,hsep⟩ := certify (x:=0) (v:=v) (by omega : 2 ≤ k/3) hf.1 hf.2 ha
    (fun i hi => by simpa using hs _ (hp i hi))
  refine ⟨p,hp,hmut,?_⟩
  intro r hr
  have hb' : ∀ i < k/3, p i ≤ r := by
    intro i hi
    have h := (hs _ (hp i hi)).1.2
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


#print axioms certify
#print axioms mutual_gap
end
end GN53.Packets.Fresh
