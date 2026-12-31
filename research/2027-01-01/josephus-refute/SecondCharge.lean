import Mathlib

namespace GN54Second

/-- Both prime factors lie below the upper end of the last band. -/
theorem shape {n s a p q : ℕ} (hs : s*s ≤ n) (ha : a+4 < 4*s)
    (he : n=p*q+a) (hp : p%2=1) (hq : q%2=1) (hl : p≤q) (hu : q ≤ s) :
    (p=q ∧ (q=s ∨ q+1=s)) ∨ (p+2=s ∧ q=s) := by
  have hq1 : s ≤ q+1 := by
    by_contra! h
    have h1 := Nat.mul_le_mul_right q hl

    have h3 : 0 ≤ (s:ℤ)-(q:ℤ)-2 := by omega
    have h4 : 0 ≤ ((s:ℤ)-(q:ℤ)-2)*((s:ℤ)+(q:ℤ)-2) :=
      mul_nonneg h3 (by omega)
    zify at hs ha he h1
    nlinarith only [hs,ha,he,h1,h4]
  by_cases h : p=q
  · exact Or.inl ⟨h,by omega⟩
  right
  have h1 : p+2 ≤ q := by omega
  have h2 : p*q+2*q ≤ q*q := by nlinarith [Nat.mul_le_mul_right q h1]
  have h3 : q=s := by
    by_contra hne
    have h4 : s=q+1 := by omega
    rw [h4] at hs ha
    nlinarith only [hs,ha,he,h2]
  subst s
  have h4 : p+4 > q := by
    by_contra! h5
    nlinarith only [hs,ha,he,Nat.mul_le_mul_right q h5]
  omega

theorem mod3 {n s a b : ℕ} (ha : n=s*s+a) (hb : b=a+2*s)
    (ht : s%3 ≠ 0) (hu : (s-2)%3 ≠ 0) (hl : 2 ≤ s)
    (h1 : a%3 ≠ 0) (h2 : b%3 ≠ 0) : n%3=0 := by
  have h : s%3=1 := by omega
  have hsq : s*s%3=1 := by rw [Nat.mul_mod,h]
  omega

theorem unique_label {n s a b p q u v : ℕ} (hs : s*s ≤ n)
    (ha : a+4 < 4*s) (hb : b+4 < 4*s)
    (he : n=p*q+a) (hf : n=u*v+b)
    (hp : p%2=1) (hq : q%2=1) (hl : p≤q) (hu : q ≤ s)
    (hx : u%2=1) (hy : v%2=1) (hi : u≤v) (hj : v ≤ s)
    (h1 : a%3 ≠ 0) (h2 : b%3 ≠ 0) (hn : n%3 ≠ 0)
    (h3 : p%3 ≠ 0) (h4 : q%3 ≠ 0) (h5 : u%3 ≠ 0) (h6 : v%3 ≠ 0) :
    a=b := by
  have A := shape hs ha he hp hq hl hu
  have B := shape hs hb hf hx hy hi hj
  have h : q=v := by omega
  subst v
  rcases A with ⟨ha1, _⟩ | ⟨hp2, hs1⟩ <;>
    rcases B with ⟨hb1, _⟩ | ⟨hu2, hs2⟩
  · subst p
    subst u
    omega
  · subst p
    exfalso
    apply hn
    apply mod3 he (show b=a+2*q by nlinarith) h4 _ (by omega) h1 h2
    rwa [show q-2=u by omega]
  · subst u
    exfalso
    apply hn
    apply mod3 hf (show a=b+2*q by nlinarith) h4 _ (by omega) h2 h1
    rwa [show q-2=p by omega]
  · have : p=u := by omega
    subst u
    omega

#print axioms shape
#print axioms unique_label
end GN54Second
