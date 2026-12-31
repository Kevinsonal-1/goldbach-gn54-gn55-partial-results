import Mathlib

open Finset
namespace GN54Refute

def Original : Prop := by
  classical
  exact
    ∀ n : ℕ, 262144 ≤ n → Even n →
      let k := Nat.log 2 n
      let M := k^3
      let P := (Finset.Ico 3 n).filter Nat.Prime
      let H := fun j : ℕ => ∃ p ∈ P, (P.filter (fun q => q < p)).card = j ∧ Nat.Prime (n-p)
      M ≤ P.card ∧ k/3 ≤ ((Finset.Icc 1 M).filter (fun c =>
        ∃ f g : ℕ → ℕ, f 2 = 0 ∧ g 2 = 1 ∧
          (∀ i ∈ Finset.Icc 3 M, f i = (f (i-1)+c)%i ∧ g i = (g (i-1)+c)%i) ∧
          H (f M) ∧ H (g M))).card

def seats (n : ℕ) := (Ico 3 n).filter Nat.Prime
def rank (s : Finset ℕ) (p : ℕ) := (s.filter (· < p)).card

theorem rank_strict {s : Finset ℕ} {p q : ℕ} (hp : p ∈ s) (lt : p < q) :
    rank s p < rank s q := by
  apply card_lt_card
  constructor
  · intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1, lt_trans (mem_filter.mp hx).2 lt⟩
  · intro h
    have hpp := h (mem_filter.mpr ⟨hp,lt⟩)
    exact lt_irrefl p (mem_filter.mp hpp).2

theorem local_rank {n p : ℕ} (hpn : p < n) :
    rank (seats n) p = (seats p).card := by
  unfold rank
  congr 1
  ext q
  simp only [seats,mem_filter,mem_Ico]
  grind

def hit (n j : ℕ) := ∃ p ∈ seats n, rank (seats n) p = j ∧ Nat.Prime (n-p)

/-- No need to count primes up to n. Check the prefix ending just before the label. -/
def blocks (n j p d : ℕ) :=
  3 ≤ p ∧ p < n ∧ p.Prime ∧ (seats p).card = j ∧ 1 < d ∧ d < n-p ∧ d ∣ n-p

theorem no_hit {n j p d : ℕ} (h : blocks n j p d) : ¬ hit n j := by
  obtain ⟨hp,hpn,hpp,hj,hd,hdn,hdv⟩ := h
  rintro ⟨q,hq,he,hpr⟩
  have hm : p ∈ seats n := mem_filter.mpr ⟨mem_Ico.mpr ⟨hp,hpn⟩,hpp⟩
  have ht := (local_rank hpn).trans hj
  have eq : q = p := by
    rcases lt_trichotomy p q with lt | eq | gt
    · have := rank_strict hm lt
      omega
    · exact eq.symm
    · have := rank_strict hq gt
      omega
  subst q
  rcases (Nat.dvd_prime hpr).mp hdv with h | h <;> omega

/-- t counts insertions starting from a circle of size two. -/
def go (c a : ℕ) : ℕ → ℕ
  | 0 => a
  | t+1 => (go c a t + c) % (t+3)

theorem forced {m c : ℕ} (hm : 2 ≤ m) (f : ℕ → ℕ)
    (hs : ∀ i ∈ Icc 3 m, f i = (f (i-1)+c)%i) :
    f m = go c (f 2) (m-2) := by
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    have h := ih (fun i hi => hs i (mem_Icc.mpr
      ⟨(mem_Icc.mp hi).1,Nat.le_succ_of_le (mem_Icc.mp hi).2⟩))
    rw [hs (m+1) (mem_Icc.mpr ⟨by omega,le_rfl⟩),Nat.add_sub_cancel,h,
        show m+1-2 = m-2+1 by omega,go,show m-2+3 = m+1 by omega]

def success (n m c : ℕ) :=
  ∃ f g : ℕ → ℕ, f 2 = 0 ∧ g 2 = 1 ∧
    (∀ i ∈ Icc 3 m, f i = (f (i-1)+c)%i ∧ g i = (g (i-1)+c)%i) ∧
    hit n (f m) ∧ hit n (g m)

/-- B may omit any number of bad seats. Exemptions X are step numbers, not endpoint pairs. -/
theorem cover {n k m : ℕ} (hn : 262144 ≤ n) (he : Even n) (hk : Nat.log 2 n = k)
    (hm : k^3 = m) (h₂ : 2 ≤ m) (B X : Finset ℕ) (p d : ℕ → ℕ)
    (hb : ∀ j ∈ B, blocks n j (p j) (d j))
    (hc : ∀ c ∈ Icc 1 m, c ∈ X ∨ go c 0 (m-2) ∈ B ∨ go c 1 (m-2) ∈ B)
    (hx : X.card < k/3) : ¬ Original := by
  classical
  intro h
  have lower : Nat.log 2 n / 3 ≤
      ((Icc 1 ((Nat.log 2 n)^3)).filter (success n ((Nat.log 2 n)^3))).card :=
    (h n hn he).2
  rw [hk,hm] at lower
  suffices sub : ((Icc 1 m).filter (success n m)) ⊆ X from
    (not_le_of_gt hx) (lower.trans (card_le_card sub))
  intro c hmem
  obtain ⟨hc',f,g,hf,hg,hs,h₁,h₂'⟩ := mem_filter.mp hmem
  rw [forced (c:=c) h₂ f (fun i hi => (hs i hi).1),hf] at h₁
  rw [forced (c:=c) h₂ g (fun i hi => (hs i hi).2),hg] at h₂'
  rcases hc c hc' with hX | hB | hB
  · exact hX
  · exact (no_hit (hb _ hB) h₁).elim
  · exact (no_hit (hb _ hB) h₂').elim

#print axioms cover
end GN54Refute
