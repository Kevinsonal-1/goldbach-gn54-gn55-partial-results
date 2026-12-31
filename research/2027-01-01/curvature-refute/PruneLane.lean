import Mathlib
namespace PruneLane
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


def Row (k n M t : ℕ) (f : ℕ → ℕ) : Prop :=
  (∀ i < t, 5 ≤ f i ∧ f i < M ∧ Nat.Prime (f i) ∧ Nat.Prime (n-f i)) ∧
  (∀ i < t-1, f i < f (i+1)) ∧
  ∀ i < t-2, ∃ r ∈ Icc 2 (k^2), Nat.Prime r ∧ f i+f (i+2)=2*f (i+1)+6*r

def future (x y h : ℕ) := y+h*(y-x)+6*h*(h+1)

theorem cheaper {a b : ℕ} (h : a ≤ b) (x y : ℕ) :
    future x y a ≤ future x y b := by
  unfold future
  gcongr

structure Label (k n M t : ℕ) where
  S : Finset ℕ
  high : ℕ → ℕ → ℕ
  cover : ∀ x, 5 ≤ x → x < M → x ∉ S → Divisor x ∨ Divisor (n-x)
  limited : ∀ x ∈ S, ∀ y ∈ S, high x y < t
  start : ∀ x ∈ S, ∀ y ∈ S, x < y → x%6=y%6 → future x y (t-2)<M → 2 ≤ high x y
  step : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x<y → y<z → 2 ≤ high x y →
    ∀ r ∈ Icc 2 (k^2), Nat.Prime r → x+z=2*y+6*r →
      future y z (t-(high x y+1)) < M → high x y+1 ≤ high y z

theorem upper {k n M t : ℕ} (ht : 3 ≤ t) (b : Label k n M t) :
    ¬ ∃ f, Row k n M t f := by
  rintro ⟨f,hf,hi,hr⟩
  have mem (i : ℕ) (h : i<t) : f i ∈ b.S := by
    obtain ⟨hl,hu,hp,hq⟩ := hf i h
    by_contra ht
    exact (b.cover _ hl hu ht).elim (keep hp) (keep hq)
  have step (i : ℕ) (h : i < t-2) :
      f i%6=f (i+1)%6 ∧ f (i+1)%6=f (i+2)%6 ∧ gap f i + 12 ≤ gap f (i+1) := by
    obtain ⟨r,hm,_,he⟩ := hr i h
    have := (mem_Icc.mp hm).1
    have units (j : ℕ) (hj : j < t) := unit6 (hf j hj).2.2.1 (hf j hj).1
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
  have hg (i : ℕ) (h : i ≤ t-2) : 6 ≤ gap f i ∧ f i%6=f (i+1)%6 := by
    have ht := hi i (by omega)
    have hm : f i%6=f (i+1)%6 := by
      by_cases hs : i<t-2
      · exact (step i hs).1
      · have he := (step (i-1) (by omega)).2.1
        rwa [show i-1+1=i by omega,show i-1+2=i+1 by omega] at he
    unfold gap
    omega
  have fit := geometry f (hf 0 (by omega)).1 (hf (t-2+1) (by omega)).2.1 hg
    (fun i h => (step i h).2.2)

  have depth (i : ℕ) (hle : i ≤ t-2) : i+2 ≤ b.high (f i) (f (i+1)) := by
    induction i with
    | zero =>
      have h := (fit 0 hle).2.2.2.2.2
      rw [Nat.sub_zero] at h
      exact b.start _ (mem 0 (by omega)) _ (mem 1 (by omega)) (hi 0 (by omega))
        (hg 0 hle).2 h
    | succ i ih =>
      obtain ⟨r,hm,hp,he⟩ := hr i hle
      have old := ih (by omega)
      have dist : future (f (i+1)) (f (i+2)) (t-2-(i+1)) < M :=
        (fit (i+1) hle).2.2.2.2.2
      have pass := b.step _ (mem i (by omega)) _ (mem (i+1) (by omega))
        _ (mem (i+2) (by omega)) (hi i (by omega)) (hi (i+1) (by omega)) (by omega)
        r hm hp he (lt_of_le_of_lt (cheaper (by omega) _ _) dist)
      exact le_trans (Nat.succ_le_succ old) pass
  have hl := depth (t-2) le_rfl
  have hu := b.limited _ (mem (t-2) (by omega)) _ (mem (t-2+1) (by omega))
  omega

theorem refute {k n : ℕ} (hk : 20 ≤ k) (hn : 2^k ≤ n) (hu : n < 2*2^k)
    (he : Even n) (b : Label k n (2^k/2) k) : ¬ Original :=
  fun h => upper (by omega) b (h k hk n hn hu he)

def low (x d : ℤ) := d*(d-2)-4*x
def highEnergy (R x d : ℤ) := 2*R*x-d*(d-R)

theorem energies {x d r R : ℤ} (hd : 0<d) (hr : 2 ≤ r) (hu : r ≤ R) :
    low x d ≤ low (x+d) (d+r) ∧ highEnergy R x d ≤ highEnergy R (x+d) (d+r) ∧
    low x d + highEnergy R x d < low (x+d) (d+r)+highEnergy R (x+d) (d+r)
      ∨ R=2 := by
  by_cases he : R=2
  · exact .inr he
  left
  have hl : low (x+d) (d+r)-low x d = (r-2)*(2*d+r) := by unfold low; ring
  have hh : highEnergy R (x+d) (d+r)-highEnergy R x d = (R-r)*(2*d+r) := by
    unfold highEnergy
    ring
  have ha : 0 < 2*d+r := by omega
  refine ⟨sub_nonneg.mp (by rw [hl]; exact mul_nonneg (by omega) ha.le),
    sub_nonneg.mp (by rw [hh]; exact mul_nonneg (by omega) ha.le),?_⟩
  nlinarith [mul_pos (by omega : 0 < R-2) ha]

#print axioms geometry
#print axioms cheaper
#print axioms upper
#print axioms refute
#print axioms energies
end PruneLane
