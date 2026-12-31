import Tagged
namespace GN53.Slots.Variance
open Finset
set_option maxHeartbeats 1200000

lemma lift_distance {a b k n : ℕ} {s : ℤ}
    (h : k ≤ Nat.dist a b ∧ Nat.dist a b + k ≤ n)
    (hs : s ≡ (a:ℤ) - b [ZMOD (n:ℤ)]) : (k:ℤ) ≤ |s| := by
  obtain ⟨z,hz⟩ := Int.modEq_iff_dvd.mp hs
  rw [abs_eq_max_neg]
  by_cases h0 : z = 0
  · subst z
    rw [mul_zero] at hz
    rcases le_total a b with h'|h'
    · rw [Nat.dist_eq_sub_of_le h'] at h
      omega
    · rw [Nat.dist_comm,Nat.dist_eq_sub_of_le h'] at h
      omega
  have hu : (n:ℤ) ≤ |(n:ℤ)*z| := by
    rw [abs_mul,Nat.abs_cast]
    exact le_mul_of_one_le_right (by positivity) (by rw [abs_eq_max_neg]; omega)
  rw [abs_eq_max_neg] at hu
  rcases le_total a b with h'|h'
  · rw [Nat.dist_eq_sub_of_le h'] at h
    omega
  · rw [Nat.dist_comm,Nat.dist_eq_sub_of_le h'] at h
    omega

def tag {d q : ℕ} (hq : 0 < q) (a : ℕ → ℤ) (f : W d) : Fin q :=
  ⟨(signed a f % q).toNat, by
    have := Int.emod_lt_of_pos (signed a f) (by omega : 0 < (q:ℤ))
    omega⟩

theorem rational_grid {k n d q : ℕ} {p : ℕ → ℕ} (hg : Gap k n d p)
    (hp : ∀ i < d, p i ≤ n) (hk : 0 < k) (hq : 0 < q) (a : ℕ → ℤ) :
    ((k:ℤ)*3^d)^2 ≤ ((q:ℤ)*k)^2 + 8*(∑ i ∈ range d, ((q:ℤ)*p i-n*a i)^2) := by
  let x : ℕ → ℤ := fun i => (q:ℤ)*p i-n*a i
  let P : ℕ → ℤ := fun i => p i
  have he (f : W d) : signed x f = q*signed P f - n*signed a f := by
    unfold signed x P
    rw [mul_sum,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    ring
  apply tagged hq hk (tag hq a) x
  intro f g ht hfg
  have ht' : signed a g ≡ signed a f [ZMOD (q:ℤ)] := by
    have h : (signed a f % q).toNat = (signed a g % q).toNat := congrArg Fin.val ht
    have h1 := Int.emod_nonneg (signed a g) (by omega : (q:ℤ) ≠ 0)
    have h2 := Int.emod_nonneg (signed a f) (by omega : (q:ℤ) ≠ 0)
    unfold Int.ModEq
    omega
  obtain ⟨z,hz⟩ := Int.modEq_iff_dvd.mp ht'
  have hc := (code_congr hp (word f)).sub (code_congr hp (word g))
  have hmod : signed P f - signed P g - n*z ≡
      (code n d p (word f):ℤ) - code n d p (word g) [ZMOD (n:ℤ)] := by
    have h₁ : signed P f - signed P g - n*z ≡ signed P f - signed P g [ZMOD (n:ℤ)] := by
      rw [Int.modEq_iff_dvd]
      exact ⟨z,by ring⟩
    exact h₁.trans hc
  have hsep := hg (word f) (word g) (by
    intro i hi
    simp only [word,dite_eq_left hi]
    exact ⟨Fin.isLt _,Fin.isLt _⟩) (by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hfg
    exact ⟨i.val,i.isLt,by simpa [word,Fin.ext_iff] using hi⟩)
  have hdist := lift_distance hsep hmod
  have hx : signed x f - signed x g = (q:ℤ)*(signed P f - signed P g - n*z) := by
    rw [he,he]
    linear_combination -(n:ℤ) * hz
  rw [hx,abs_mul,Nat.abs_cast]
  exact mul_le_mul_of_nonneg_left hdist (by positivity)

theorem spread {k n d : ℕ} {p : ℕ → ℕ} (hg : Gap k n d p)
    (hp : ∀ i < d, p i ≤ n) (hk : 0 < k) :
    (k*3^d)^2 ≤ k^2 + 8*(∑ i ∈ range d, (p i)^2) := by
  have h := rational_grid hg hp hk (by decide : 0 < 1) (fun _ => 0)
  simp only [Nat.cast_one,one_mul,mul_zero,sub_zero] at h
  exact_mod_cast h

#print axioms rational_grid
#print axioms spread
end GN53.Slots.Variance
