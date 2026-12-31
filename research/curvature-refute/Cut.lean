import Mathlib
namespace CutGraph
open Finset

def Original : Prop := by
  classical
  exact
    ∀ k : ℕ, 20 ≤ k →
      let N : ℕ := 2 ^ k
      ∀ n : ℕ, N ≤ n → n < 2*N → Even n →
        ∃ f : ℕ → ℕ,
          (∀ i < k, 5 ≤ f i ∧ f i < N/2 ∧ Nat.Prime (f i) ∧ Nat.Prime (n-f i)) ∧
          (∀ i < k-1, f i < f (i+1)) ∧
          ∀ i < k-2, ∃ r ∈ Finset.Icc 2 (k^2), Nat.Prime r ∧
            f i + f (i+2) = 2*f (i+1) + 6*r

def Divisor (a : ℕ) : Prop := ∃ d, 2 ≤ d ∧ d < a ∧ d ∣ a

theorem keep {a : ℕ} (hp : a.Prime) : ¬ Divisor a := by
  rintro ⟨d,hl,hu,hd⟩
  exact (show d ≠ 1 by omega) ((Nat.prime_def_lt.mp hp).2 d hu hd)

theorem unit6 {a : ℕ} (hp : a.Prime) (ha : 5 ≤ a) : a%6=1 ∨ a%6=5 := by
  have h2 : a%2 ≠ 0 := fun h =>
    keep hp ⟨2,by omega,by omega,Nat.dvd_of_mod_eq_zero h⟩
  have h3 : a%3 ≠ 0 := fun h =>
    keep hp ⟨3,by omega,by omega,Nat.dvd_of_mod_eq_zero h⟩
  omega

def gap (f : ℕ → ℕ) (i : ℕ) := f (i+1)-f i

/-- A pair at step i must fit the entire remaining convex tail. -/
def Fits (M q i x y : ℕ) : Prop :=
  5 ≤ x ∧ x < y ∧ x%6=y%6 ∧ 6+12*i ≤ y-x ∧ 5+6*i*i ≤ x ∧
  y+(q-i)*(y-x)+6*(q-i)*(q-i+1) < M

theorem geometry {M q : ℕ} (f : ℕ → ℕ)
    (h0 : 5 ≤ f 0) (hend : f (q+1)<M)
    (hgap : ∀ i ≤ q, 6 ≤ gap f i ∧ f i%6=f (i+1)%6)
    (hb : ∀ i < q, gap f i+12 ≤ gap f (i+1)) :
    ∀ i ≤ q, Fits M q i (f i) (f (i+1)) := by
  have front (i : ℕ) (hi : i ≤ q) : 6+12*i ≤ gap f i ∧ 5+6*i*i ≤ f i := by
    induction i with
    | zero => simpa using And.intro (hgap 0 hi).1 h0
    | succ i ih =>
      obtain ⟨hd,hx⟩ := ih (by omega)
      have ht := hb i hi
      have he : f (i+1)=f i+gap f i := by unfold gap at *; omega
      constructor
      · omega
      · nlinarith
  have tail (t i : ℕ) (hi : i+t=q) :
      f (i+1)+t*gap f i+6*t*(t+1)<M := by
    induction t generalizing i with
    | zero => simp at hi; subst i; simpa using hend
    | succ t ih =>
      have hp := ih (i+1) (by omega)
      have ht := hb i (by omega)
      have he : f (i+1+1)=f (i+1)+gap f (i+1) := by unfold gap at *; omega
      nlinarith [Nat.mul_le_mul_left t ht]
  intro i hi
  have ⟨hd,hx⟩ := front i hi
  have ht := tail (q-i) i (by omega)
  unfold gap at *
  exact ⟨by omega,by omega,(hgap i hi).2,hd,hx,ht⟩

/-- S may overestimate the prime pairs. P may overestimate the possible bends. -/
structure Barrier (k n M : ℕ) where
  S : Finset ℕ
  P : Finset ℕ
  mark : ℕ → ℕ → ℕ → Prop
  modulus : ℕ → ℕ → ℕ
  cover : ∀ x, 5 ≤ x → x < M → x ∉ S → Divisor x ∨ Divisor (n-x)
  roots : ∀ r ∈ Icc 2 (k^2), r ∉ P → Divisor r
  first : ∀ x ∈ S, ∀ y ∈ S, Fits M (k-2) 0 x y → mark 0 x y
  last : ∀ x ∈ S, ∀ y ∈ S, Fits M (k-2) (k-2) x y → ¬ mark (k-2) x y
  cut : ∀ i < k-2, ∀ y ∈ S, ∀ x ∈ S, Fits M (k-2) i x y → mark i x y →
      ∀ z ∈ S, Fits M (k-2) (i+1) y z → ¬ mark (i+1) y z →
        ∀ r ∈ P, (x+z) % modulus i y ≠ (2*y+6*r) % modulus i y

def Row (k n M : ℕ) (f : ℕ → ℕ) : Prop :=
  (∀ i < k, 5 ≤ f i ∧ f i < M ∧ Nat.Prime (f i) ∧ Nat.Prime (n-f i)) ∧
  (∀ i < k-1, f i < f (i+1)) ∧
  ∀ i < k-2, ∃ r ∈ Icc 2 (k^2), Nat.Prime r ∧ f i+f (i+2)=2*f (i+1)+6*r

theorem exclude {k n M : ℕ} (hk : 20 ≤ k) (b : Barrier k n M) :
    ¬ ∃ f, Row k n M f := by
  rintro ⟨f,hf,hi,hr⟩
  have mem (i : ℕ) (h : i<k) : f i ∈ b.S := by
    obtain ⟨hl,hu,hp,hq⟩ := hf i h
    by_contra ht
    exact (b.cover _ hl hu ht).elim (keep hp) (keep hq)
  have step (i : ℕ) (h : i < k-2) :
      f i%6=f (i+1)%6 ∧ f (i+1)%6=f (i+2)%6 ∧ gap f i + 12 ≤ gap f (i+1) := by
    obtain ⟨r,hm,_,he⟩ := hr i h
    have := (mem_Icc.mp hm).1
    have units (j : ℕ) (hj : j < k) := unit6 (hf j hj).2.2.1 (hf j hj).1
    have u := units i (by omega)
    have v := units (i+1) (by omega)
    have w := units (i+2) (by omega)
    have huv := hi i (by omega)
    have hvw := hi (i+1) (by omega)
    change f i + f (i+1+1) = 2*f (i+1)+6*r at he
    change f (i+1+1)%6=1 ∨ f (i+1+1)%6=5 at w
    change f i%6=f (i+1)%6 ∧ f (i+1)%6=f (i+1+1)%6 ∧ gap f i + 12 ≤ gap f (i+1)
    unfold gap
    omega
  have hg (i : ℕ) (h : i ≤ k-2) : 6 ≤ gap f i ∧ f i%6=f (i+1)%6 := by
    have ht := hi i (by omega)
    have hm : f i%6=f (i+1)%6 := by
      by_cases hs : i<k-2
      · exact (step i hs).1
      · have he := (step (i-1) (by omega)).2.1
        rwa [show i-1+1=i by omega,show i-1+2=i+1 by omega] at he
    unfold gap
    omega
  have fit := geometry f (hf 0 (by omega)).1 (hf (k-2+1) (by omega)).2.1 hg
    (fun i h => (step i h).2.2)
  have pass (i : ℕ) (h : i ≤ k-2) : b.mark i (f i) (f (i+1)) := by
    induction i with
    | zero => exact b.first _ (mem _ (by omega)) _ (mem _ (by omega)) (fit 0 h)
    | succ i ih =>
      obtain ⟨r,hm,hp,he⟩ := hr i h
      have hin : r ∈ b.P := by
        by_contra hout
        exact keep hp (b.roots _ hm hout)
      by_contra hs
      exact b.cut i h _ (mem (i+1) (by omega)) _ (mem i (by omega))
        (fit i (by omega)) (ih (by omega)) _ (mem (i+2) (by omega)) (fit (i+1) h) hs
        r hin (congrArg (fun z => z % b.modulus i (f (i+1))) he)
  exact b.last _ (mem (k-2) (by omega)) _ (mem (k-2+1) (by omega))
    (fit _ le_rfl) (pass _ le_rfl)

theorem refute {k n : ℕ} (hk : 20 ≤ k) (hn : 2^k ≤ n) (hu : n < 2*2^k)
    (he : Even n) (b : Barrier k n (2^k/2)) : ¬ Original :=
  fun h => exclude hk b (h k hk n hn hu he)

#print axioms geometry
#print axioms exclude
#print axioms refute
end CutGraph

