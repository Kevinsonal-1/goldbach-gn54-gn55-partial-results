import Core9
namespace GN53.Slots
open Finset
set_option maxHeartbeats 1000000

def Gap (k r d : ℕ) (p : ℕ → ℕ) : Prop :=
  ∀ f g : ℕ → ℕ, (∀ i < d, f i < 3 ∧ g i < 3) → (∃ i < d, f i ≠ g i) →
    k ≤ Nat.dist (code r d p f) (code r d p g) ∧
    Nat.dist (code r d p f) (code r d p g) + k ≤ r

def Universal (k d : ℕ) (p : ℕ → ℕ) : Prop := ∀ r ≥ 2^k, Gap k r d p

def word {d : ℕ} (f : Fin d → Fin 3) (i : ℕ) : ℕ := if h : i < d then f ⟨i,h⟩ else 0

lemma arc {a b i j k n : ℕ} (ha : a < n) (hb : b < n) (hi : i < k) (hj : j < k)
    (hk : k ≤ n) (h : (a+i)%n = (b+j)%n) :
    (k ≤ Nat.dist a b ∧ Nat.dist a b + k ≤ n) → False := by
  have cut (x : ℕ) (hx : x < n+n) : x%n = if x<n then x else x-n := by
    split
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega : x-n<n)]
  rw [cut _ (by omega),cut (b+j) (by omega)] at h
  rcases le_total a b with hl|hl
  · rw [Nat.dist_eq_sub_of_le hl]
    split_ifs at h <;> omega
  · rw [Nat.dist_comm,Nat.dist_eq_sub_of_le hl]
    split_ifs at h <;> omega

theorem packing {k n d : ℕ} {p : ℕ → ℕ} (hn : 0 < n) (hk : k ≤ n)
    (h : Gap k n d p) : k * 3^d ≤ n := by
  let C := fun f : Fin d → Fin 3 => code n d p (word f)
  let u : Fin k × (Fin d → Fin 3) → Fin n := fun v =>
    ⟨(C v.2 + v.1.val)%n,Nat.mod_lt _ hn⟩
  have inj : Function.Injective u := by
    rintro ⟨i,f⟩ ⟨j,g⟩ he
    have heq : (C f+i.val)%n = (C g+j.val)%n := congrArg Fin.val he
    have hc (a : Fin d → Fin 3) : C a < n := Nat.mod_lt _ hn
    have hfg : f = g := by
      by_contra hne
      obtain ⟨a,ha⟩ := Function.ne_iff.mp hne
      apply arc (hc f) (hc g) i.isLt j.isLt hk heq
      apply h
      · intro l hl
        simp only [word,dite_eq_left hl]
        exact ⟨Fin.isLt _,Fin.isLt _⟩
      · refine ⟨a.val,a.isLt,?_⟩
        simpa [word,Fin.ext_iff] using ha
    subst g
    have hh : i.val ≡ j.val [MOD n] := Nat.ModEq.add_left_cancel' (C f) heq
    have hij := Nat.ModEq.eq_of_lt_of_lt hh (i.isLt.trans_le hk) (j.isLt.trans_le hk)
    rw [Fin.ext hij]
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective u inj

theorem universal_packing {k d : ℕ} {p : ℕ → ℕ} (h : Universal k d p) :
    k * 3^d ≤ 2^k :=
  packing (by positivity) Nat.lt_two_pow_self.le (h _ le_rfl)

#print axioms packing
#print axioms universal_packing
end GN53.Slots

