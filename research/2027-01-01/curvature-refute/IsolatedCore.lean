import Mathlib
namespace IsolatedCore
open Finset
open scoped Classical
noncomputable section

variable {α : Type*} (E : α → α → Prop) (c : ℕ → α)

structure Rigid (m : ℕ) : Prop where
  forward : ∀ i < m, ∀ y, E (c i) y ↔ i+1 < m ∧ y = c (i+1)
  reverse : ∀ i < m, ∀ y, E y (c i) ↔ 0 < i ∧ y = c (i-1)

def Walk (f : ℕ → α) (t : ℕ) : Prop := ∀ j < t, E (f j) (f (j+1))

variable {E c} {m : ℕ}

theorem advance (h : Rigid E c m) {f : ℕ → α} {t j i : ℕ}
    (hf : Walk E f t) (hi : i < m) (he : f j=c i)
    (d : ℕ) (hd : j+d ≤ t) :
    i+d < m ∧ f (j+d) = c (i+d) := by
  induction d with
  | zero => exact ⟨hi,he⟩
  | succ d ih =>
    obtain ⟨ha,hb⟩ := ih (by omega)
    have hs := hf (j+d) (by omega)
    rw [hb] at hs
    exact (h.forward _ ha _).mp hs

theorem retreat (h : Rigid E c m) {f : ℕ → α} {t j i : ℕ}
    (hf : Walk E f t) (hi : i < m) (hj : j ≤ t) (he : f j=c i)
    (d : ℕ) (hd : d ≤ j) :
    d ≤ i ∧ f (j-d) = c (i-d) := by
  induction d with
  | zero => exact ⟨Nat.zero_le _,he⟩
  | succ d ih =>
    obtain ⟨ha,hb⟩ := ih (by omega)
    have hs := hf (j-(d+1)) (by omega)
    rw [show j-(d+1)+1=j-d by omega,hb] at hs
    obtain ⟨hp,hq⟩ := (h.reverse (i-d) (by omega) _).mp hs
    exact ⟨by omega, by rw [hq]; congr 1⟩

theorem confined (h : Rigid E c m) {f : ℕ → α} {t j i : ℕ}
    (hf : Walk E f t) (hi : i < m) (hj : j ≤ t) (he : f j=c i) :
    j ≤ i ∧ i+(t-j) < m ∧ t < m := by
  have hl := (retreat h hf hi hj he j (by omega)).1
  have hr := (advance h hf hi he (t-j) (by omega)).1
  exact ⟨hl,hr,by omega⟩

theorem self_walk (h : Rigid E c m) : Walk E c (m-1) := by
  intro i hi
  exact (h.forward i (by omega) _).mpr ⟨by omega,rfl⟩

theorem no_full (h : Rigid E c m) {k : ℕ} (hm : m ≤ k-2)
    {f : ℕ → α} (hf : Walk E f (k-2)) {i j : ℕ} (hi : i < m)
    (hj : j ≤ k-2) : f j ≠ c i := by
  intro he
  exact (not_lt.mpr hm) (confined h hf hi hj he).2.2

theorem unique_states (h : Rigid E c m) :
    Set.InjOn c (↑(range m) : Set ℕ) := by
  intro i hi j hj he
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  have hl := (confined h (self_walk h) hj' (by omega) he).1
  have hr := (confined h (self_walk h) hi' (by omega) he.symm).1
  omega

/-- If two one-sided survivals are small, many roots fail both extra sieves. -/
theorem both_hit (S A B : Finset α) (d : ℕ)
    (h : d + A.card + B.card ≤ S.card) : d ≤ (S \ (A ∪ B)).card := by
  have h₀ := card_union_le A B
  have h₁ := le_card_sdiff (A ∪ B) S
  omega

theorem factors {a b p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hd : p ∣ a) (he : q ∣ b) (ha : p < a) (hb : q < b)
    (h : Nat.Coprime a b) :
    ¬a.Prime ∧ ¬b.Prime ∧ p≠q := by
  refine ⟨?_,?_,?_⟩
  · intro hx
    have := (Nat.prime_def_lt.mp hx).2 p ha hd
    have := hp.two_le
    omega
  · intro hx
    have := (Nat.prime_def_lt.mp hx).2 q hb he
    have := hq.two_le
    omega
  · rintro rfl
    have hg := Nat.dvd_gcd hd he
    rw [h.gcd_eq_one] at hg
    exact hp.ne_one (Nat.eq_one_of_dvd_one hg)

#print axioms advance
#print axioms retreat
#print axioms confined
#print axioms self_walk
#print axioms no_full
#print axioms unique_states
#print axioms both_hit
#print axioms factors
end
end IsolatedCore
