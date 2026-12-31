import Mathlib

namespace DeadPrefix
open Finset
open scoped Classical
noncomputable section

/-- A tube of offsets of width X/30 can be steered to every target
offset by a bend in the upper half of the original range. -/
theorem steer {X a b c A B C : ℕ} (h : 120 ≤ X)
    (ha : a < X/30) (hb : b < X/30) (hc : c < X/30)
    (hd : A+C=2*B+6*(3*X/4)) :
    ∃ r : ℕ, X ≤ 2*r ∧ r ≤ X ∧ r+2*b=3*X/4+a+c ∧
      (A+6*a)+(C+6*c) = 2*(B+6*b)+6*r := by
  refine ⟨3*X/4+a+c-2*b,?_⟩
  omega

variable {α : Type*} (P : Finset α) (f : α → ℕ → ℕ) (good : ℕ → ℕ → Prop)

def cleanPrefix (u : α) (j : ℕ) : Prop := ∀ i < j, good i (f u i)
def next (u : α) (j : ℕ) : Finset ℕ :=
  (P.filter fun v => ∀ i < j, f v i=f u i).image fun v => f v j

/-- P consists only of entire continuations. Maximize a genuinely
good prefix among these, not an arbitrary partial walk. -/
theorem exhaust {k : ℕ} (hP : P.Nonempty)
    (bad : ∀ u ∈ P, ¬cleanPrefix f good u k) :
    ∃ j < k, ∃ u ∈ P, cleanPrefix f good u j ∧ ∀ z ∈ next P f u j, ¬good j z := by
  let J := (range (k+1)).filter fun j => ∃ u ∈ P, cleanPrefix f good u j
  obtain ⟨u,hu⟩ := hP
  have h0 : 0 ∈ J := mem_filter.mpr ⟨mem_range.mpr (by omega),u,hu,by simp [cleanPrefix]⟩
  have hJ : J.Nonempty := ⟨0,h0⟩
  let j := J.max' hJ
  have hj : j ∈ J := max'_mem J hJ
  obtain ⟨hr,v,hv,hg⟩ := mem_filter.mp hj
  have hjk : j < k := by
    have hle := mem_range.mp hr
    have hne : j ≠ k := fun e => bad v hv (e ▸ hg)
    omega
  refine ⟨j,hjk,v,hv,hg,?_⟩
  intro z hz hgz
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
  obtain ⟨hw',he⟩ := mem_filter.mp hw
  have hs : j+1 ∈ J := by
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),w,hw',?_⟩
    intro i hi
    by_cases h : i=j
    · subst i
      exact hgz
    · have hi' : i < j := by omega
      rw [he i hi']
      exact hg i hi'
  have : j+1 ≤ j := le_max' J (j+1) hs
  omega

theorem same_side {p a b W : ℕ} (hp : W < p) (hab : a ≤ b+W) (hba : b ≤ a+W)
    (ha : p ∣ a) (hb : p ∣ b) : a=b := by
  rcases lt_trichotomy a b with h|h|h
  · have := Nat.le_of_dvd (by omega : 0 < b-a) (Nat.dvd_sub hb ha)
    omega
  · exact h
  · have := Nat.le_of_dvd (by omega : 0 < a-b) (Nat.dvd_sub ha hb)
    omega

theorem cross_side {p a b n W : ℕ} (hab : a ≤ b+W) (hba : b ≤ a+W)
    (hn : b ≤ n) (ha : p ∣ a) (hb : p ∣ n-b) :
    ∃ d ∈ Icc (n-W) (n+W), p ∣ d := by
  exact ⟨a+(n-b),mem_Icc.mpr (by omega),dvd_add ha hb⟩

def value (n : ℕ) (s : Bool) (z : ℕ) := if s then n-z else z

theorem one_charge {S : Finset ℕ} {n W : ℕ}
    (w : ∀ x ∈ S, ∀ y ∈ S, x ≤ y+W)
    (hn : ∀ x ∈ S, x ≤ n) (q : ℕ → ℕ) (side : ℕ → Bool)
    (large : ∀ z ∈ S, W < q z)
    (divides : ∀ z ∈ S, q z ∣ value n (side z) z) :
    Set.InjOn (fun z => (q z,side z)) (↑S : Set ℕ) := by
  intro x hx y hy he
  have hq : q x=q y := (Prod.mk.inj he).1
  have hs : side x=side y := (Prod.mk.inj he).2
  have a := divides x hx
  have b := divides y hy
  rw [← hq,← hs] at b
  have hxy := w x hx y hy
  have hyx := w y hy x hx
  have ax := hn x hx
  have ay := hn y hy
  cases e : side x with
  | false =>
    simp [value,e] at a b
    exact same_side (large x hx) hxy hyx a b
  | true =>
    simp [value,e] at a b
    have := same_side (large x hx) (by omega) (by omega) a b
    omega

theorem layer_cost {k : ℕ} (hP : P.Nonempty)
    (bad : ∀ u ∈ P, ¬cleanPrefix f good u k)
    {ι : Type*} (bins : Finset ι) (killed : ℕ → ι → Finset ℕ)
    (cover : ∀ j < k, ∀ u ∈ P, cleanPrefix f good u j →
      ∀ z ∈ next P f u j, ¬good j z → ∃ b ∈ bins, z ∈ killed j b) :
    ∃ j < k, ∃ u ∈ P, cleanPrefix f good u j ∧
      (next P f u j).card ≤ ∑ b ∈ bins, (killed j b).card := by
  obtain ⟨j,hj,u,hu,hg,hz⟩ := exhaust P f good hP bad
  refine ⟨j,hj,u,hu,hg,?_⟩
  have sub : next P f u j ⊆ bins.biUnion (killed j) :=
    fun z h => mem_biUnion.mpr (cover j hj u hu hg z h (hz z h))
  exact (card_le_card sub).trans card_biUnion_le

#print axioms steer
#print axioms exhaust
#print axioms same_side
#print axioms cross_side
#print axioms one_charge
#print axioms layer_cost
end
end DeadPrefix

