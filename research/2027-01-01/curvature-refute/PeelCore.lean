import Mathlib
namespace PeelCore
open Finset
variable {α : Type*} (E : α → α → Prop)

def peel (S : Set α) : Set α :=
  {v | v ∈ S ∧ (∃ u ∈ S, E u v) ∧ ∃ w ∈ S, E v w}

def core (S : Set α) : ℕ → Set α
  | 0 => S
  | h+1 => peel E (core S h)

def run (S : Set α) (t : ℕ) (f : ℕ → α) : Prop :=
  (∀ i ≤ t, f i ∈ S) ∧ (∀ i < t, E (f i) (f (i+1)))

def existsRun (S : Set α) (t : ℕ) : Prop := ∃ f, run E S t f

theorem once (S : Set α) (t : ℕ) :
    existsRun E S (t+2) ↔ existsRun E (peel E S) t := by
  constructor
  · rintro ⟨f,hf,hr⟩
    refine ⟨fun i => f (i+1), ?_, fun i hi => hr (i+1) (by omega)⟩
    intro i hi
    exact ⟨hf _ (by omega), ⟨f i,hf _ (by omega),hr i (by omega)⟩,
      ⟨f (i+2),hf _ (by omega),hr (i+1) (by omega)⟩⟩
  · rintro ⟨f,hf,hr⟩
    obtain ⟨u,hu,heu⟩ := (hf 0 (Nat.zero_le _)).2.1
    obtain ⟨w,hw,hew⟩ := (hf t le_rfl).2.2
    let g : ℕ → α := fun i => if i = 0 then u else if i ≤ t+1 then f (i-1) else w
    have center (i : ℕ) (hi : i ≤ t) : g (i+1) = f i := by
      simp [g,hi]
    refine ⟨g,?_,?_⟩
    · rintro (_|i) hi
      · simpa [g] using hu
      by_cases h : i ≤ t
      · rw [center i h]
        exact (hf i h).1
      · simpa [g,h] using hw
    · rintro (_|i) hi
      · rw [center 0 (Nat.zero_le _)]
        simpa [g] using heu
      rw [center i (by omega)]
      by_cases h : i<t
      · rw [center (i+1) h]
        exact hr i h
      · have he : i=t := by omega
        subst i
        simpa [g] using hew

theorem exact_core (S : Set α) (h t : ℕ) :
    existsRun E S (t+2*h) ↔ existsRun E (core E S h) t := by
  induction h generalizing t with
  | zero => simp [core]
  | succ h ih =>
    rw [show t+2*(h+1)=t+2+2*h by omega, ih, once,core]

theorem increasing {t : ℕ} {S : Set α} {f : ℕ → α}
    (hf : run E S t f) (code : α → ℕ)
    (edge : ∀ v ∈ S, ∀ w ∈ S, E v w → code v < code w)
    (i j : ℕ) (hi : i<j) (hj : j≤t) : code (f i)<code (f j) := by
  induction j with
  | zero => omega
  | succ j ih =>
    have step := edge _ (hf.1 j (by omega)) _ (hf.1 (j+1) hj) (hf.2 j hj)
    by_cases h : i=j
    · subst i
      exact step
    exact lt_trans (ih (by omega) (by omega)) step

theorem capacity {t h : ℕ} {S : Set α}
    (hr : existsRun E S (t+2*h)) (code : α → ℕ)
    (edge : ∀ v ∈ core E S h, ∀ w ∈ core E S h, E v w → code v < code w)
    (bins : Finset ℕ) (covers : ∀ v ∈ core E S h, code v ∈ bins) :
    t+1 ≤ bins.card := by
  obtain ⟨f,hf⟩ := (exact_core E S h t).mp hr
  rw [← card_range (t+1)]
  apply card_le_card_of_injOn (fun i => code (f i))
  · intro i hi
    exact covers _ (hf.1 i (Nat.le_of_lt_succ (mem_range.mp hi)))
  · intro i hi j hj he
    have a := Nat.le_of_lt_succ (mem_range.mp hi)
    have b := Nat.le_of_lt_succ (mem_range.mp hj)
    rcases lt_trichotomy i j with h|h|h
    · exact ((increasing E hf code edge i j h b).ne he).elim
    · exact h
    · exact ((increasing E hf code edge j i h a).ne he.symm).elim

theorem pack {ι : Type*} (A : Finset ι) (V : ι → Set α)
    (hd : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → Disjoint (V i) (V j))
    (B : Finset α) (hits : ∀ i ∈ A, ∃ x ∈ B, x ∈ V i) : A.card ≤ B.card := by
  classical
  choose f hf using fun i : A => hits i i.property
  rw [← card_attach]
  apply card_le_card_of_injOn f
  · exact fun i _ => (hf i).1
  · intro i _ j _ he
    apply Subtype.ext
    by_contra h
    have mem := (hf i).2
    rw [he] at mem
    exact Set.disjoint_left.mp (hd i i.property j j.property h) mem (hf j).2

#print axioms once
#print axioms exact_core
#print axioms increasing
#print axioms capacity
#print axioms pack
end PeelCore
