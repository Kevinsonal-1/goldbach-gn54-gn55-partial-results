import Fans10
namespace GN53.Packets.Three.Labels
open Finset Filter
open Barycenter.BV.Dynamic.Rich (P3)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

def cap (k : ℕ) := 2^(2*k/5)
def key (k : ℕ) (xs : List ℕ) :=
  match xs with
  | [r,b,_] => if r*b ≤ cap k then r*b else r
  | _ => 0
def tag (k n p : ℕ) := key k (n-p).primeFactorsList
def Valid (k n p : ℕ) := 4*len k < p ∧ p ≤ 5*len k ∧ P3 n (sieveLevel k) p
def Shape (k n p a : ℕ) : Prop := ∃ r b c : ℕ,
  r.Prime ∧ b.Prime ∧ c.Prime ∧ sieveLevel k < r ∧ r ≤ b ∧ b ≤ c ∧
  n-p = r*b*c ∧
    ((a = r*b ∧ a ≤ cap k ∧ ¬ a.Prime) ∨
      (a = r ∧ cap k < r*b ∧ cap k < b^2 ∧ cap k*c < n))
def Safe (k n p a : ℕ) :=
  (a=0 ∧ order n p ≤ 2) ∨
    (sieveLevel k < a ∧ a ≤ cap k ∧ a ∣ n-p ∧ Shape k n p a)

lemma labelled {k n p : ℕ} (hk : 30000 ≤ k) (hu : n < 2*2^k)
    (hp : Valid k n p) : Safe k n p (tag k n p) := by
  obtain ⟨_,_,_,hq,hr,ht⟩ := hp
  have hs : (n-p).primeFactorsList.Pairwise (· ≤ ·) :=
    (Nat.primeFactorsList_sorted _).pairwise
  have he := Nat.prod_primeFactorsList (show n-p ≠ 0 by omega)
  have hpr : ∀ l ∈ (n-p).primeFactorsList, Nat.Prime l ∧ sieveLevel k < l := by
    intro l h
    have hl := Nat.prime_of_mem_primeFactorsList h
    exact ⟨hl,lt_of_not_ge (fun hle => hr l hl hle (Nat.dvd_of_mem_primeFactorsList h))⟩
  unfold Safe tag order
  generalize (n-p).primeFactorsList = xs at *
  rcases xs with _|⟨r, _|⟨b, _|⟨c, _|⟨x,t⟩⟩⟩⟩
  · exact Or.inl ⟨rfl,by simp⟩
  · exact Or.inl ⟨rfl,by simp⟩
  · exact Or.inl ⟨rfl,by simp⟩
  · obtain ⟨hr,hl⟩ := hpr r (by simp)
    have hb := (hpr b (by simp)).1
    have hc := (hpr c (by simp)).1
    simp only [List.pairwise_cons,List.mem_cons,forall_eq_or_imp] at hs
    have hrb := hs.1.1
    have hbc := hs.2.1.1
    have hprod : n-p = r*b*c := by simpa [mul_assoc] using he.symm
    have hcap : r ≤ cap k := by
      apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (Nat.zero_le _)
      calc
        r^3 = r*r*r := by ring
        _ ≤ r*b*c := Nat.mul_le_mul (Nat.mul_le_mul_left _ hrb) (hrb.trans hbc)
        _ ≤ 2*2^k := by omega
        _ ≤ (cap k)^3 := by
          unfold cap
          rw [←pow_succ',←pow_mul]
          exact Nat.pow_le_pow_right (by decide) (by omega)
    right
    rw [key]
    split
    · rename_i ha
      have hmul : ¬ Nat.Prime (r*b) := by
        intro h
        have h₁ := (Nat.prime_dvd_prime_iff_eq hr h).mp (dvd_mul_right r b)
        have h₂ := Nat.mul_lt_mul_of_pos_left hb.one_lt hr.pos
        omega
      refine ⟨hl.trans_le (Nat.le_mul_of_pos_right r hb.pos),ha,
        hprod.symm ▸ dvd_mul_right (r*b) c,r,b,c,hr,hb,hc,hl,hrb,hbc,hprod,Or.inl ⟨rfl,ha,hmul⟩⟩
    · rename_i ha
      have hlt := not_le.mp ha
      have hd : r ∣ n-p := by rw [hprod,mul_assoc]; exact dvd_mul_right _ _
      refine ⟨hl,hcap,hd,r,b,c,hr,hb,hc,hl,hrb,hbc,hprod,Or.inr ⟨rfl,hlt,?_,?_⟩⟩
      · rw [sq]; exact hlt.trans_le (Nat.mul_le_mul_right b hrb)
      exact (Nat.mul_lt_mul_of_pos_right hlt hc.pos).trans_le (by omega)
  simp at ht
  omega

lemma occupied {k n a : ℕ} (h : sieveLevel k < a)
    {P : Finset ℕ} (hp : ∀ p∈P, Valid k n p ∧ a ∣ n-p) :
    P.card ≤ len k / sieveLevel k + 1 := by
  let z := sieveLevel k
  have hz : 0 < z := by unfold z sieveLevel; positivity
  let f := fun p => (5*len k-p)/z
  have sep (p q : ℕ) (h₁ : p∈P) (h₂ : q∈P) (he : f p = f q) : p ≤ q := by
    obtain ⟨⟨_,hu,_,h₀,_⟩,hd⟩ := hp p h₁
    obtain ⟨_,hd'⟩ := hp q h₂
    by_contra! hlt
    have hv : a ∣ p-q := by
      rw [show p-q = n-q-(n-p) by omega]
      exact Nat.dvd_sub hd' hd
    have hh := Nat.le_of_dvd (by omega : 0 < p-q) hv
    have h₃ := Nat.div_mul_le_self (5*len k-p) z
    have h₄ := Nat.lt_mul_div_succ (5*len k-q) hz
    rw [mul_add,mul_one,mul_comm z] at h₄
    unfold f at he
    rw [← he] at h₄
    change z < a at h
    omega
  calc
    _ ≤ (range (len k / z + 1)).card := by
      apply card_le_card_of_injOn f
      · intro p h₁
        have h₂ := (hp p h₁).1.1
        exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : 5*len k-p ≤ len k)))
      intro p h₁ q h₂ he
      exact le_antisymm (sep p q h₁ h₂ he) (sep q p h₂ h₁ he.symm)
    _ = _ := card_range _

#print axioms labelled
#print axioms occupied
end
end GN53.Packets.Three.Labels
