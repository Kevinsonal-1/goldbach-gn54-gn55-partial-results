import AverageDegree
/- Ternary code conversion and circle lemma adapted from local Core9.lean.
   In addition, direct b-choice coefficients can be taken modulo any
   r meeting the stated margin. -/
namespace GN53.General.Sparse.Words
open Finset
noncomputable section
set_option maxHeartbeats 1200000

def digit (a : ℕ) : ℤ := if a = 0 then 0 else if a = 1 then 1 else -1
def value (n p a : ℕ) := if a = 0 then 0 else if a = 1 then p else n-p

def code (n d : ℕ) (p f : ℕ → ℕ) :=
  (∑ i ∈ range d, value n (p i) (f i)) % n

lemma code_congr {n d : ℕ} {p : ℕ → ℕ} (hb : ∀ i < d, p i ≤ n) (f : ℕ → ℕ) :
    (∑ i ∈ range d, digit (f i) * p i) ≡ (code n d p f : ℤ) [ZMOD (n:ℤ)] := by
  have hh : (∑ i ∈ range d, digit (f i) * p i) ≡
      (∑ i ∈ range d, (value n (p i) (f i) : ℤ)) [ZMOD (n:ℤ)] := by
    apply Int.ModEq.sum
    intro i hi
    have h := hb _ (mem_range.mp hi)
    unfold digit value
    split_ifs <;> simp [Int.modEq_iff_dvd, Nat.cast_sub h]
  apply hh.trans
  rw [← Nat.cast_sum, Int.natCast_modEq_iff]
  exact (Nat.mod_modEq _ _).symm

lemma circle {a b n k : ℕ} {s : ℤ}
    (hc : s ≡ (a:ℤ)-b [ZMOD (n:ℤ)]) (hs : ∀ z : ℤ, (k:ℤ) ≤ |s+n*z|) :
    k ≤ Nat.dist a b ∧ Nat.dist a b + k ≤ n ∨ n < Nat.dist a b := by
  obtain ⟨z,hz⟩ := Int.modEq_iff_dvd.mp hc
  have h0 := hs z
  have h1 := hs (z+1)
  have h2 := hs (z-1)
  rw [mul_add, mul_one] at h1
  rw [mul_sub, mul_one] at h2
  simp only [abs_eq_max_neg] at h0 h1 h2
  rcases le_total a b with h | h
  · rw [Nat.dist_eq_sub_of_le h]
    omega
  · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le h]
    omega

theorem bridge {n k d : ℕ} {p : ℕ → ℕ} (hn : 0 < n)
    (hb : ∀ i < d, p i ≤ n) (hs : ∀ c : ℕ → ℤ, (∀ i < d, |c i| ≤ 2) → (∃ i < d, c i ≠ 0) →
      ∀ z : ℤ, (k:ℤ) ≤ |(∑ i ∈ range d, c i * p i) + n*z|)
    (f g : ℕ → ℕ) (hfg : ∀ i < d, f i < 3 ∧ g i < 3) (hne : ∃ i < d, f i ≠ g i) :
    k ≤ Nat.dist (code n d p f) (code n d p g) ∧
      Nat.dist (code n d p f) (code n d p g) + k ≤ n := by
  let c := fun i => digit (f i) - digit (g i)
  have hc : ∀ i < d, |c i| ≤ 2 := by
    intro i _
    unfold c digit
    split_ifs <;> norm_num
  have he : ∃ i < d, c i ≠ 0 := by
    obtain ⟨i,hi,he⟩ := hne
    refine ⟨i,hi,?_⟩
    have h := hfg i hi
    unfold c digit
    split_ifs <;> omega
  have hcon := (code_congr hb f).sub (code_congr hb g)
  rw [← sum_sub_distrib] at hcon
  simp only [← sub_mul] at hcon
  refine (circle hcon (hs c hc he)).resolve_right ?_
  have ha : code n d p f < n := Nat.mod_lt _ hn
  have hb' : code n d p g < n := Nat.mod_lt _ hn
  rcases le_total (code n d p f) (code n d p g) with h | h
  · rw [Nat.dist_eq_sub_of_le h]
    omega
  · rw [Nat.dist_comm,Nat.dist_eq_sub_of_le h]
    omega


def word (r d : ℕ) (x f : ℕ → ℕ) := (∑ i ∈ range d, f i * x i) % r

theorem full_circle {B d k X : ℕ} {x : ℕ → ℕ} (hk : 0 < k) (hw : Wide B d k X x)
    {r : ℕ} (hr : B*(d*(2*X))+k ≤ r) (f g : ℕ → ℕ)
    (hfg : ∀ i < d, f i ≤ B ∧ g i ≤ B) (hne : ∃ i < d, f i ≠ g i) :
    k ≤ Nat.dist (word r d x f) (word r d x g) ∧ Nat.dist (word r d x f) (word r d x g)+k ≤ r := by
  have cong (a : ℕ → ℕ) :
      (∑ i ∈ range d, (a i:ℤ)*x i) ≡ (word r d x a:ℤ) [ZMOD (r:ℤ)] := by
    simp only [← Nat.cast_mul,← Nat.cast_sum,Int.natCast_modEq_iff]
    exact (Nat.mod_modEq _ _).symm
  have hs := digits hw hfg hne r hr
  refine (circle ((cong f).sub (cong g)) (fun z => ?_)).resolve_right ?_
  · have h0 := hs z
    rwa [mul_comm z] at h0
  · have h1 : word r d x f < r := Nat.mod_lt _ (by omega)
    have h2 : word r d x g < r := Nat.mod_lt _ (by omega)
    rcases le_total (word r d x f) (word r d x g) with h|h
    · rw [Nat.dist_eq_sub_of_le h]
      omega
    · rw [Nat.dist_comm,Nat.dist_eq_sub_of_le h]
      omega

#print axioms full_circle
#print axioms bridge
end
end GN53.General.Sparse.Words
