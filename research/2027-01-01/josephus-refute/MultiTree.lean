import SharedWheel
open Finset SharedWheel
namespace GN54Multi

def residues (r : ℕ) : Finset ℕ := (range 30).filter fun x =>
  x%2=1 ∧ x%3 ≠ 0 ∧ x%3 ≠ r%3 ∧ x%5 ≠ 0 ∧ x%5 ≠ r%5

theorem cap30 (r : ℕ) (hr : r<30) (he : r%2=0) (h3 : r%3 ≠ 0) :
    (residues r).card = if r%5=0 then 4 else 3 := by
  interval_cases r <;> first | omega | decide +kernel

theorem ordinary {n p : ℕ} (he : n%2=0) (h3 : n%3 ≠ 0)
    (hp : 16384 < p) (hc : Nat.Coprime 30 p)
    {X : Finset ℕ} (t : ℕ → ℕ)
    (ha : ∀ a ∈ X, 7 ≤ a ∧ a ≤ 470941 ∧ a.Prime ∧ a%2=1 ∧
      a%3 ≠ n%3 ∧ a%5 ≠ n%5) :
    ((struck n p X).image t).card ≤ if n%5=0 then 4 else 3 := by
  have hr (a : ℕ) (h : a ∈ X) : a%30 ∈ residues (n%30) := by
    obtain ⟨hl,_,hpr,hodd,hx,hy⟩ := ha a h
    have hq : a%3 ≠ 0 := by
      intro hh
      rcases (Nat.dvd_prime hpr).mp (Nat.dvd_of_mod_eq_zero hh) with h'|h' <;> omega
    have ht : a%5 ≠ 0 := by
      intro hh
      rcases (Nat.dvd_prime hpr).mp (Nat.dvd_of_mod_eq_zero hh) with h'|h' <;> omega
    rw [residues,mem_filter,mem_range]
    exact ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩
  have h := per_factor (n:=n) (L:=7) (A:=470941) t hc
    (fun a h => ⟨(ha a h).1,(ha a h).2.1⟩) hr
  have hd : (470941-7)/(30*p) = 0 := Nat.div_eq_of_lt (by omega)
  rw [hd,zero_add,mul_one,cap30 _ (by omega) (by omega) (by omega)] at h
  simpa only [Nat.mod_mod_of_dvd n (show 5 ∣ 30 by decide)] using h

/-- A conditional bound given a sparse list of exceptions from the finite check. -/
theorem aggregate {P : Finset ℕ} (H : ℕ → Finset ℕ)
    (hP : 2 ≤ P.card) (cap : ∀ p ∈ P, (H p).card ≤ 4)
    (exc : ∀ p ∈ P, (H p).card = 4 → ∀ q ∈ P, q ≠ p → (H q).card ≤ 2) :
    (P.biUnion H).card ≤ 3*P.card := by
  refine card_biUnion_le.trans ?_
  by_cases hx : ∃ p ∈ P, (H p).card = 4
  · obtain ⟨p,hp,he⟩ := hx
    have hsum : (∑ q ∈ P.erase p, (H q).card) ≤ ∑ _ ∈ P.erase p, 2 := by
      exact sum_le_sum fun q h => exc p hp he q (mem_erase.mp h).2 (mem_erase.mp h).1
    rw [sum_const,smul_eq_mul,card_erase_of_mem hp] at hsum
    rw [← add_sum_erase P (fun q => (H q).card) hp]
    omega
  · have hsum : (∑ q ∈ P, (H q).card) ≤ ∑ _ ∈ P, 3 := by
      apply sum_le_sum
      intro q h
      have hn : (H q).card ≠ 4 := fun hh => hx ⟨q,h,hh⟩
      have := cap q h
      omega
    rw [sum_const,smul_eq_mul] at hsum
    omega

#print axioms ordinary
#print axioms aggregate
end GN54Multi
