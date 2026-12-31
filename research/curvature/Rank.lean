import Mathlib
namespace CurvatureRank
def Frozen : Prop := by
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

def Path (E : ℕ → ℕ → ℕ → Prop) (d x y : ℕ) :=
  ∃ f : ℕ → ℕ, f 0 = x ∧ f 1 = y ∧ ∀ i < d, E (f i) (f (i+1)) (f (i+2))

theorem start (E : ℕ → ℕ → ℕ → Prop) (x y : ℕ) : Path E 0 x y :=
  ⟨fun i => if i = 0 then x else y, rfl, rfl, fun i hi => by omega⟩

theorem prepend {E : ℕ → ℕ → ℕ → Prop} {d x y z : ℕ} (h : E x y z)
    (hp : Path E d y z) : Path E (d+1) x y := by
  obtain ⟨f,h0,h1,hf⟩ := hp
  refine ⟨fun i => Nat.casesOn i x f, rfl, h0, ?_⟩
  intro i hi
  cases i with
  | zero =>
    change E x (f 0) (f 1)
    rwa [h0,h1]
  | succ i => exact hf i (by omega)

def goodRanks (d : ℕ) (c : ℕ → ℕ → ℕ) := ∀ x y, 1 ≤ c x y ∧ c x y ≤ d

def crosses (E : ℕ → ℕ → ℕ → Prop) (d : ℕ) :=
  ∀ c : ℕ → ℕ → ℕ, goodRanks d c → ∃ x y z, E x y z ∧ c x y ≤ c y z

theorem dual (E : ℕ → ℕ → ℕ → Prop) (d : ℕ) :
    (∃ x y, Path E d x y) ↔ crosses E d := by
  classical
  constructor
  · rintro ⟨x,y,f,_,_,hf⟩ c hc
    by_contra! h
    have bound (i : ℕ) (hi : i ≤ d) : c (f i) (f (i+1)) + i ≤ d := by
      induction i with
      | zero => exact (hc _ _).2
      | succ i ih =>
        change c (f (i+1)) (f (i+2)) + (i+1) ≤ d
        have hl := h _ _ _ (hf i hi)
        have := ih (by omega)
        omega
    have := bound d le_rfl
    have := (hc (f d) (f (d+1))).1
    omega
  · intro h
    by_contra! hn
    have bad (x y : ℕ) : ∃ t, ¬ Path E t x y := ⟨d,hn x y⟩
    let c := fun x y => Nat.find (bad x y)
    have hc : goodRanks d c := by
      intro x y
      refine ⟨?_, Nat.find_min' (bad x y) (hn x y)⟩
      have := Nat.find_spec (bad x y)
      change ¬ Path E (c x y) x y at this
      by_contra! he
      rw [show c x y = 0 by omega] at this
      exact this (start E x y)
    obtain ⟨x,y,z,he,hl⟩ := h c hc
    have hm := (hc x y).1
    have hp : Path E (c x y-1) y z :=
      not_not.mp (Nat.find_min (bad y z) (show c x y - 1 < c y z by omega))
    have hx := prepend he hp
    rw [Nat.sub_add_cancel hm] at hx
    exact Nat.find_spec (bad x y) hx

def node (N n x : ℕ) := 5 ≤ x ∧ x < N/2 ∧ Nat.Prime x ∧ Nat.Prime (n-x)
def bend (k x y z : ℕ) := ∃ r ∈ Finset.Icc 2 (k^2), Nat.Prime r ∧ x+z = 2*y+6*r
def edge (k N n x y z : ℕ) :=
  node N n x ∧ node N n y ∧ node N n z ∧ x < y ∧ y < z ∧ bend k x y z

theorem criterion : Frozen ↔
    ∀ k : ℕ, 20 ≤ k → let N : ℕ := 2^k
      ∀ n : ℕ, N ≤ n → n < 2*N → Even n → crosses (edge k N n) (k-2) := by
  constructor
  · intro h k hk N n hn hu he
    obtain ⟨f,hf,hi,hr⟩ := h k hk n hn hu he
    apply (dual _ _).mp
    exact ⟨f 0,f 1,f,rfl,rfl,fun i h => ⟨hf i (by omega),hf (i+1) (by omega),
      hf (i+2) (by omega),hi i (by omega),hi (i+1) (by omega),hr i h⟩⟩
  · intro h k hk N n hn hu he
    obtain ⟨x,y,f,_,_,hf⟩ := (dual _ _).mpr (h k hk n hn hu he)
    refine ⟨f,?_,?_,fun i h => (hf i h).2.2.2.2.2⟩
    · intro i hi
      by_cases h : i < k-2
      · exact (hf i h).1
      · have := (hf (i-2) (by omega)).2.2.1
        rw [Nat.sub_add_cancel (by omega : 2 ≤ i)] at this
        exact this
    · intro i hi
      by_cases h : i < k-2
      · exact (hf i h).2.2.2.1
      · have := (hf (i-1) (by omega)).2.2.2.2.1
        rwa [show i-1+1=i by omega,show i-1+2=i+1 by omega] at this


open Finset

/-- A finite multiset of legal triples with its outgoing excess covered by b pairs. -/
def flow (E : ℕ → ℕ → ℕ → Prop) (d : ℕ) :=
  ∃ (m b : ℕ) (x y z u v : ℕ → ℕ), (d-1)*b < m ∧
    (∀ i < m, E (x i) (y i) (z i)) ∧
    ∀ w : ℕ → ℕ → ℕ, ∑ i ∈ range m, w (x i) (y i) ≤
      (∑ i ∈ range m, w (y i) (z i)) + ∑ i ∈ range b, w (u i) (v i)

theorem balance (E : ℕ → ℕ → ℕ → Prop) (d : ℕ) (hd : 1 ≤ d) :
    crosses E d ↔ flow E d := by
  constructor
  · intro h
    obtain ⟨_,_,f,_,_,hf⟩ := (dual _ _).mpr h
    refine ⟨d,1,f,fun i => f (i+1),fun i => f (i+2),fun _ => f 0,
      fun _ => f 1, by omega,hf,?_⟩
    intro w
    let g := fun i => w (f i) (f (i+1))
    have e := sum_range_succ' g d
    rw [sum_range_succ] at e
    rw [sum_range_one]
    change ∑ i ∈ range d, g i ≤ (∑ i ∈ range d, g (i+1)) + g 0
    omega
  · rintro ⟨m,b,x,y,z,u,v,hm,he,hb⟩ c hc
    by_contra! hn
    let w := fun x y => c x y - 1
    have hi (i : ℕ) (h : i ∈ range m) : w (y i) (z i) + 1 ≤ w (x i) (y i) := by
      have := hn _ _ _ (he i (mem_range.mp h))
      have := (hc (y i) (z i)).1
      dsimp [w]
      omega
    have hs := sum_le_sum hi
    rw [sum_add_distrib,sum_const,card_range,smul_eq_mul,mul_one] at hs
    have ht : ∑ i ∈ range b, w (u i) (v i) ≤ ∑ _i ∈ range b, (d-1) :=
      sum_le_sum fun i _ => Nat.sub_le_sub_right (hc _ _).2 1
    rw [sum_const,card_range,smul_eq_mul,mul_comm] at ht
    have := hb w
    omega

theorem flow_criterion : Frozen ↔
    ∀ k : ℕ, 20 ≤ k → let N : ℕ := 2^k
      ∀ n : ℕ, N ≤ n → n < 2*N → Even n → flow (edge k N n) (k-2) := by
  rw [criterion]
  exact ⟨fun h k hk n hn hu he => (balance _ _ (by omega : 1 ≤ k-2)).mp (h k hk n hn hu he),
    fun h k hk n hn hu he => (balance _ _ (by omega : 1 ≤ k-2)).mpr (h k hk n hn hu he)⟩


/-- Defective triples cost d units. The excess of outgoing over incoming pairs
costs d-1 units per copy. No disjointness or independence is required. -/
def budget (E : ℕ → ℕ → ℕ → Prop) (d : ℕ) :=
  ∃ (m b : ℕ) (x y z u v err : ℕ → ℕ),
    (d-1)*b + d*(∑ i ∈ range m, err i) < m ∧
    (∀ i < m, E (x i) (y i) (z i) ∨ 1 ≤ err i) ∧
    ∀ w : ℕ → ℕ → ℕ, ∑ i ∈ range m, w (x i) (y i) ≤
      (∑ i ∈ range m, w (y i) (z i)) + ∑ i ∈ range b, w (u i) (v i)

theorem with_loss (E : ℕ → ℕ → ℕ → Prop) (d : ℕ) (hd : 1 ≤ d) :
    crosses E d ↔ budget E d := by
  constructor
  · intro h
    obtain ⟨m,b,x,y,z,u,v,hm,he,hb⟩ := (balance _ _ hd).mp h
    exact ⟨m,b,x,y,z,u,v,fun _ => 0,by simpa using hm,fun i hi => Or.inl (he i hi),hb⟩
  · rintro ⟨m,b,x,y,z,u,v,err,hm,he,hb⟩ c hc
    by_contra! hn
    let w := fun x y => c x y - 1
    have hi (i : ℕ) (h : i ∈ range m) :
        w (y i) (z i) + 1 ≤ w (x i) (y i) + d*err i := by
      have hy := hc (y i) (z i)
      dsimp [w]
      rcases he i (mem_range.mp h) with h'|h'
      · have := hn _ _ _ h'
        omega
      · have := Nat.mul_le_mul_left d h'
        omega
    have hs := sum_le_sum hi
    rw [sum_add_distrib,sum_const,card_range,smul_eq_mul,mul_one,
      sum_add_distrib,← Finset.mul_sum] at hs
    have ht : ∑ i ∈ range b, w (u i) (v i) ≤ ∑ _i ∈ range b, (d-1) :=
      sum_le_sum fun i _ => Nat.sub_le_sub_right (hc _ _).2 1
    rw [sum_const,card_range,smul_eq_mul,mul_comm] at ht
    have := hb w
    omega

theorem budget_criterion : Frozen ↔
    ∀ k : ℕ, 20 ≤ k → let N : ℕ := 2^k
      ∀ n : ℕ, N ≤ n → n < 2*N → Even n → budget (edge k N n) (k-2) := by
  rw [criterion]
  exact ⟨fun h k hk n hn hu he => (with_loss _ _ (by omega : 1 ≤ k-2)).mp (h k hk n hn hu he),
    fun h k hk n hn hu he => (with_loss _ _ (by omega : 1 ≤ k-2)).mpr (h k hk n hn hu he)⟩

end CurvatureRank
#print axioms CurvatureRank.criterion
#print axioms CurvatureRank.flow_criterion
#print axioms CurvatureRank.budget_criterion
