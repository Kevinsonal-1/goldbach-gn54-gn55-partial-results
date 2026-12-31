import Mathlib
namespace Guarded
open Finset
open scoped Classical
noncomputable section

variable (T : ℕ → Finset ℕ) (E : ℕ → ℕ → ℕ → ℕ → Prop) (q : ℕ) (D : ℕ → ℕ)
def nextSet (i x y : ℕ) := (T (i+2)).filter (E i x y)
def weakRow (i x : ℕ) := (T (i+1)).filter fun y =>
  i < q ∧ (nextSet T E i x y).card < 3*D (i+2)
def losses (i : ℕ) := ∑ x ∈ T i, (weakRow T E q D i x).card
def risky (i : ℕ) := (T i).filter fun x => D (i+1) ≤ (weakRow T E q D i x).card

theorem few (i : ℕ) (h : losses T E q D i < D i*D (i+1)) :
    (risky T E q D i).card < D i := by
  by_contra! h'
  apply (not_le.mpr h)
  calc
    D i*D (i+1) ≤ (risky T E q D i).card * D (i+1) := Nat.mul_le_mul_right _ h'
    _ = ∑ _x ∈ risky T E q D i, D (i+1) := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ x ∈ risky T E q D i, (weakRow T E q D i x).card :=
      sum_le_sum fun x hx => (mem_filter.mp hx).2
    _ ≤ losses T E q D i := sum_le_sum_of_subset (filter_subset _ _)

theorem escape (A B C : Finset ℕ) (h : B.card+C.card < A.card) :
    ∃ z ∈ A, z ∉ B ∧ z ∉ C := by
  by_contra! hn
  have hs : A ⊆ B ∪ C := by
    intro z hz
    rw [mem_union]
    exact or_iff_not_imp_left.mpr (hn z hz)
  exact (not_le.mpr h) ((card_le_card hs).trans (card_union_le _ _))

def Safe (i x y : ℕ) : Prop :=
  x ∈ T i ∧ y ∈ T (i+1) ∧ y ∉ weakRow T E q D i x ∧ y ∉ risky T E q D (i+1)


def children (i x y : ℕ) :=
  nextSet T E i x y \ (weakRow T E q D (i+1) y ∪ risky T E q D (i+2))

theorem descend {i x y z : ℕ} (hs : Safe T E q D i x y)
    (hz : z ∈ children T E q D i x y) : E i x y z ∧ Safe T E q D (i+1) y z := by
  obtain ⟨h,hn⟩ := mem_sdiff.mp hz
  have ⟨ht,he⟩ := mem_filter.mp h
  exact ⟨he,hs.2.1,ht,fun hw => hn (mem_union.mpr (.inl hw)),
    fun hr => hn (mem_union.mpr (.inr hr))⟩

theorem many (h : ∀ i, losses T E q D i < D i*D (i+1))
    {i x y : ℕ} (hi : i < q) (hs : Safe T E q D i x y) :
    D (i+2)+2 ≤ (children T E q D i x y).card := by
  obtain ⟨_,hy,hw,hr⟩ := hs
  have ha : 3*D (i+2) ≤ (nextSet T E i x y).card :=
    le_of_not_gt fun ht => hw (mem_filter.mpr ⟨hy,hi,ht⟩)
  have hb : (weakRow T E q D (i+1) y).card < D (i+2) :=
    lt_of_not_ge fun ht => hr (mem_filter.mpr ⟨hy,ht⟩)
  have hc := few T E q D (i+2) (h _)

  let A := nextSet T E i x y
  let B := weakRow T E q D (i+1) y
  let C := risky T E q D (i+2)
  have hh : A ⊆ children T E q D i x y ∪ (B ∪ C) := by
    intro z hz
    by_cases h' : z ∈ B ∪ C
    · exact mem_union.mpr (.inr h')
    · exact mem_union.mpr (.inl (mem_sdiff.mpr ⟨hz,h'⟩))
  have ha' := (card_le_card hh).trans (card_union_le _ _)
  have hc' := card_union_le B C
  unfold A B C at *
  omega

theorem advance (h : ∀ i, losses T E q D i < D i*D (i+1))
    {i x y : ℕ} (hi : i < q) (hs : Safe T E q D i x y) :
    ∃ z, E i x y z ∧ Safe T E q D (i+1) y z := by
  have hp := many T E q D h hi hs
  obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0 < (children T E q D i x y).card)
  exact ⟨z,descend T E q D hs hz⟩

theorem seed (h : ∀ i, losses T E q D i < D i*D (i+1))
    (ha : D 0 ≤ (T 0).card) (hb : 2*D 1 ≤ (T 1).card) :
    ∃ x y, Safe T E q D 0 x y := by
  have h0 := few T E q D 0 (h _)
  have h1 := few T E q D 1 (h _)
  obtain ⟨x,hx,hxr,_⟩ := escape (T 0) (risky T E q D 0) ∅ (by simp; omega)
  have hw : (weakRow T E q D 0 x).card < D 1 :=
    lt_of_not_ge fun ht => hxr (mem_filter.mpr ⟨hx,ht⟩)
  obtain ⟨y,hy,hyw,hyr⟩ := escape (T 1) (weakRow T E q D 0 x) (risky T E q D 1) (by omega)
  exact ⟨x,y,hx,hy,hyw,hyr⟩

theorem extend (h : ∀ i, losses T E q D i < D i*D (i+1))
    (d i x y : ℕ) (hi : i+d=q) (hs : Safe T E q D i x y) :
    ∃ f : ℕ → ℕ, f 0=x ∧ f 1=y ∧ ∀ j < d, E (i+j) (f j) (f (j+1)) (f (j+2)) := by
  induction d generalizing i x y with
  | zero => exact ⟨fun j => if j=0 then x else y,rfl,rfl,fun j hj => by omega⟩
  | succ d ih =>
    obtain ⟨z,he,hz⟩ := advance T E q D h (by omega : i < q) hs
    obtain ⟨f,h0,h1,hf⟩ := ih (i+1) y z (by omega) hz
    refine ⟨fun j => Nat.casesOn j x f,rfl,h0,?_⟩
    intro j hj
    cases j with
    | zero =>
      change E i x (f 0) (f 1)
      rwa [h0,h1]
    | succ j =>
      have hj' := hf j (by omega)
      rw [show i+1+j=i+(j+1) by omega] at hj'
      exact hj'


variable (G : ℕ → ℕ → ℕ → Prop)

def guarded (i x y z : ℕ) := G i x y → E i x y z ∧ G (i+1) y z

theorem project {f : ℕ → ℕ} (h0 : G 0 (f 0) (f 1))
    (hh : ∀ i < q, guarded E G i (f i) (f (i+1)) (f (i+2))) :
    (∀ i ≤ q, G i (f i) (f (i+1))) ∧
    (∀ i < q, E i (f i) (f (i+1)) (f (i+2))) := by
  have hg (i : ℕ) (hi : i ≤ q) : G i (f i) (f (i+1)) := by
    induction i with
    | zero => exact h0
    | succ i ih => exact (hh i hi (ih (by omega))).2
  exact ⟨hg,fun i hi => (hh i hi (hg i hi.le)).1⟩

theorem obtain_chain (h0 : ∀ x ∈ T 0, ∀ y ∈ T 1, G 0 x y)
    (ha : D 0 ≤ (T 0).card) (hb : 2*D 1 ≤ (T 1).card)
    (h : ∀ i, losses T (guarded E G) q D i < D i*D (i+1)) :
    ∃ f : ℕ → ℕ, (∀ i ≤ q, G i (f i) (f (i+1))) ∧
      ∀ i < q, E i (f i) (f (i+1)) (f (i+2)) := by
  obtain ⟨x,y,hs⟩ := seed _ _ _ _ h ha hb
  obtain ⟨f,hx,hy,hf⟩ := extend _ _ _ _ h q 0 x y (by omega) hs
  simp only [zero_add] at hf
  apply Exists.intro f
  apply project E q G _ hf
  rw [hx,hy]
  exact h0 x hs.1 y hs.2.1

def goodPoint (k n B : ℕ) (J : Finset ℕ) (i x : ℕ) : Prop :=
  5 ≤ x ∧ x < 2^k/2 ∧
  (∀ p : ℕ, p.Prime → p ≤ B → ¬ p ∣ x ∧ ¬ p ∣ n-x) ∧
  (i ∈ J → x.Prime ∧ (n-x).Prime)

def link (k n B : ℕ) (J : Finset ℕ) (i x y z : ℕ) : Prop :=
  goodPoint k n B J i x ∧ goodPoint k n B J (i+1) y ∧ goodPoint k n B J (i+2) z ∧
  x < y ∧ y < z ∧ ∃ r ∈ Icc 2 (k^2), r.Prime ∧ x+z=2*y+6*r

theorem selected {k n B : ℕ} (J : Finset ℕ) (hk : 20 ≤ k)
    (h0 : ∀ x ∈ T 0, ∀ y ∈ T 1, G 0 x y)
    (ha : D 0 ≤ (T 0).card) (hb : 2*D 1 ≤ (T 1).card)
    (h : ∀ i, losses T (guarded (link k n B J) G) (k-2) D i < D i*D (i+1)) :
    ∃ f : ℕ → ℕ, (∀ i < k, goodPoint k n B J i (f i)) ∧
      (∀ i < k-1, f i < f (i+1)) ∧
      ∀ i < k-2, ∃ r ∈ Icc 2 (k^2), r.Prime ∧ f i+f (i+2)=2*f (i+1)+6*r := by
  obtain ⟨f,_,hf⟩ := obtain_chain _ _ _ _ _ h0 ha hb h
  refine ⟨f,?_,?_,fun i hi => (hf i hi).2.2.2.2.2⟩
  · intro i hi
    by_cases hl : i < k-2
    · exact (hf i hl).1
    · have hx := (hf (i-2) (by omega)).2.2.1
      rwa [show i-2+2=i by omega] at hx
  · intro i hi
    by_cases hl : i < k-2
    · exact (hf i hl).2.2.2.1
    · have hx := (hf (i-1) (by omega)).2.2.2.2.1
      rwa [show i-1+1=i by omega, show i-1+2=i+1 by omega] at hx

#print axioms many
#print axioms extend
#print axioms project
#print axioms obtain_chain
#print axioms selected
end
end Guarded

