import Smooth
open Finset
noncomputable section
namespace GN53.ChenSmooth

lemma restrict_cube (S : Finset ℕ) (t : ℕ → ℝ) (F : ℝ → ℝ) (b : ℝ)
    (ht : ∀ p ∈ S, 0 ≤ t p) (hf : ∀ x, b ≤ x → F x = 0) :
    cube S t F 0 = cube (S.filter fun p => t p < b) t F 0 := by
  unfold cube
  symm
  apply sum_subset (powerset_mono.mpr (filter_subset _ _))
  intro a ha ho
  have h : ∃ p ∈ a, b ≤ t p := by
    by_contra! he
    exact ho (mem_powerset.mpr fun p hp => mem_filter.mpr
      ⟨mem_powerset.mp ha hp,he p hp⟩)
  obtain ⟨p,hp,hh⟩ := h
  have hle : b ≤ ∑ q ∈ a, t q := hh.trans
    (single_le_sum (fun q hq => ht q (mem_powerset.mp ha hq)) hp)
  rw [zero_add,hf _ hle,mul_zero]

theorem positive_needs_two (S : Finset ℕ) (t : ℕ → ℝ) (F : ℝ → ℝ) (b : ℝ)
    (ht : ∀ p ∈ S, 0 ≤ t p) (hf : ∀ x, b ≤ x → F x = 0)
    (h₀ : F 0 = 1) (h₁ : ∀ x, F x ≤ 1)
    (h : 0 < -cube S t F 0) : 2 ≤ (S.filter fun p => t p < b).card := by
  rw [restrict_cube S t F b ht hf] at h
  by_contra! he
  have hs := (show (S.filter fun p => t p < b).card = 0 ∨
      (S.filter fun p => t p < b).card = 1 by omega)
  rcases hs with h₂|h₂
  · rw [card_eq_zero.mp h₂] at h
    norm_num [cube,h₀] at h
  obtain ⟨q,hq⟩ := card_eq_one.mp h₂
  rw [hq,show ({q}:Finset ℕ) = insert q ∅ from rfl,pivot (by simp)] at h
  simp [cube,h₀] at h
  linarith [h₁ (t q)]

def marked (X Y m r : ℕ) : Prop :=
  r.Prime ∧ X < r ∧ r ≤ Y ∧ ∃ s, m = r*s ∧ ∀ p : ℕ, p.Prime → p ∣ s → Y < p

lemma unique {X Y m r q : ℕ} (hr : marked X Y m r) (hq : marked X Y m q) : r = q := by
  obtain ⟨rp,_,hy,s,hs,hl⟩ := hr
  obtain ⟨qp,_,hq,t,ht,_⟩ := hq
  have hd : q ∣ r*s := by rw [←hs,ht]; exact dvd_mul_right _ _
  rcases qp.dvd_mul.mp hd with h|h
  · exact ((Nat.prime_dvd_prime_iff_eq qp rp).mp h).symm
  exact False.elim (hq.not_gt (hl q qp h))

theorem negative {X Y r u v : ℕ} (hr : marked X Y (u*v) r)
    (hv : v.Prime) (hyv : Y < v) (t : ℕ → ℝ) (F : ℝ → ℝ) (b : ℝ)
    (hb : 0 < b) (ht : ∀ p, X < p → b ≤ t p)
    (h₀ : F 0 = 1) (hf : ∀ x, b ≤ x → F x = 0) :
    X < u ∧ -cube u.primeFactors t F 0 = -1 := by
  obtain ⟨rp,hx,hy,s,hs,hl⟩ := hr
  have hr : r ∣ u := by
    rcases rp.dvd_mul.mp (show r ∣ u*v by rw [hs]; exact dvd_mul_right _ _) with h|h
    · exact h
    have := (Nat.prime_dvd_prime_iff_eq rp hv).mp h
    omega
  have hu : 0 < u := by
    by_contra! hh
    have he : s = 0 := (Nat.mul_eq_zero.mp (show r*s=0 by rw [←hs];simp [show u=0 by omega])).resolve_left rp.ne_zero
    have := hl r rp (by simp [he])
    omega
  have he : ∀ p ∈ u.primeFactors, b ≤ t p := by
    intro p hp
    obtain ⟨pp,hd,_⟩ := Nat.mem_primeFactors.mp hp
    have h : p ∣ r*s := by rw [←hs];exact dvd_mul_of_dvd_left hd _
    apply ht
    rcases pp.dvd_mul.mp h with h|h
    · rwa [(Nat.prime_dvd_prime_iff_eq pp rp).mp h]
    exact hx.trans (hy.trans_lt (hl p pp h))
  refine ⟨hx.trans_le (Nat.le_of_dvd hu hr),?_⟩
  rw [restrict_cube _ t F b (fun p hp => hb.le.trans (he p hp)) hf,filter_false_of_mem
    (fun p hp => (he p hp).not_gt)]
  simp [cube,h₀]

#print axioms restrict_cube
#print axioms positive_needs_two
#print axioms unique
#print axioms negative
end GN53.ChenSmooth
