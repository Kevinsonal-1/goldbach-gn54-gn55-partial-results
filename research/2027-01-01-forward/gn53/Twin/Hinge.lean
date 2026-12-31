import Rough
open Finset GN53.Packets GN53.Packets.Chen GN53.Packets.Slice
open scoped Classical
noncomputable section
namespace GN53.ChenProbe
set_option maxHeartbeats 2000000

def rows (k n : ℕ) := ((range n) ×ˢ (range n)).filter (fun x =>
  1 < x.1 ∧ (∀ r : ℕ, r.Prime → r ∣ x.1 → n ≤ r^8) ∧
  x.2.Prime ∧ n^7 ≤ x.2^24 ∧ 4*len k < n-x.1*x.2 ∧ n-x.1*x.2 ≤ 5*len k ∧
  (n-x.1*x.2).Prime)

def shortRows (k n : ℕ) := (rows k n).filter (fun x => light n x.1)
def H (k n : ℕ) := 2*(rows k n).card + (shortRows k n).card

lemma map_bound {k n : ℕ} (T : ℕ → Finset ℕ)
    (A : Finset (ℕ × ℕ)) (h : ∀ p ∈ sift k n, ¬ (n-p).Prime →
      ∀ b ∈ T p, b ∈ large n p ∧ ((n-p)/b,b) ∈ A) :
    ∑ p ∈ (sift k n).filter (fun p => ¬ (n-p).Prime), (T p).card ≤ A.card := by
  rw [←card_sigma]
  let f : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun x => ((n-x.1)/x.2,x.2)
  have hs {p b : ℕ} (hp : p ∈ (sift k n).filter (fun p => ¬ (n-p).Prime))
      (hb : b ∈ T p) : n-(n-p)/b*b = p := by
    obtain ⟨hp,hc⟩ := mem_filter.mp hp
    have hd := (mem_filter.mp (h p hp hc b hb).1).1
    have hq := (mem_filter.mp hp).2.2.1
    rw [Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactorsList (List.mem_toFinset.mp hd))]
    omega
  refine card_le_card_of_injOn f ?_ ?_
  · rintro ⟨p,b⟩ hh
    obtain ⟨hu,hb⟩ := mem_sigma.mp hh
    obtain ⟨hp,hc⟩ := mem_filter.mp hu
    exact (h p hp hc b hb).2
  rintro ⟨p,b⟩ hh ⟨p',b'⟩ hh' he
  obtain ⟨hu,hb⟩ := mem_sigma.mp hh
  obtain ⟨hu',hb'⟩ := mem_sigma.mp hh'
  simp only [f,Prod.mk.injEq] at he
  obtain ⟨eq,rfl⟩ := he
  have h₁ := hs hu hb
  have h₂ := hs hu' hb'
  rw [eq] at h₁
  have e : p = p' := h₁.symm.trans h₂
  rw [e]

lemma pair_mem {k n p b : ℕ} (h : p ∈ sift k n) (he : ¬ (n-p).Prime)
    (hb : b ∈ large n p) : ((n-p)/b,b) ∈ rows k n := by
  obtain ⟨hi,hp,hq,_,hr⟩ := mem_filter.mp h
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
  obtain ⟨hm,hb⟩ := mem_filter.mp hb
  have hbp := Nat.prime_of_mem_primeFactorsList (List.mem_toFinset.mp hm)
  have hd := Nat.dvd_of_mem_primeFactorsList (List.mem_toFinset.mp hm)
  have hh := Nat.div_mul_cancel hd
  have haz : 1 < (n-p)/b := by
    have h₁ := Nat.div_pos (Nat.le_of_dvd (by omega) hd) hbp.pos
    by_contra! ha
    rw [show (n-p)/b = 1 by omega,one_mul] at hh
    exact he (hh ▸ hbp)
  have h₁ := Nat.div_le_self (n-p) b
  have h₂ := Nat.le_of_dvd (by omega) hd
  have ha : ∀ r : ℕ, r.Prime → r ∣ (n-p)/b → n ≤ r^8 := by
    intro r hr' hdiv
    have hd' : r ∣ n-p := (dvd_mul_of_dvd_left hdiv b).trans (dvd_of_eq hh)
    exact hr r ((Nat.mem_primeFactorsList (show n-p ≠ 0 by omega)).mpr ⟨hr',hd'⟩)
  refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by dsimp;omega),
    mem_range.mpr (by dsimp;omega)⟩,haz,ha,hbp,le_of_not_gt hb,?_⟩
  simp only [hh,show n-(n-p)=p by omega]
  exact ⟨hl,hu,hp⟩

theorem count_bound {k n : ℕ} (hk : 2200 ≤ k) (hn : 2^k ≤ n) (hu : n < 2*2^k) :
    4*(sift k n).card ≤ total k n + H k n + 4*(exacts k n).card := by
  let A := (sift k n).filter (fun p => ¬ (n-p).Prime)
  have hc : (sift k n).card ≤ A.card + (exacts k n).card := by
    have hs : sift k n ⊆ A ∪ exacts k n := by
      intro p hp
      by_cases he : (n-p).Prime
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hp,by
          simp [fac,Nat.primeFactorsList_prime he]⟩,he⟩)
      exact mem_union_left _ (mem_filter.mpr ⟨hp,he⟩)
    exact (card_le_card hs).trans (card_union_le _ _)
  have he : (∑ p ∈ A, hitsCount n p) ≤ total k n :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)).trans
      (total_le hk hu)
  have h₁ := map_bound (k:=k) (n:=n) (large n) (rows k n)
    (fun _ h hc _ hb => ⟨hb,pair_mem h hc hb⟩)
  have h₂ := map_bound (k:=k) (n:=n) (extra n) (shortRows k n) (by
    intro p hp hh b hb
    obtain ⟨hb,hl⟩ := mem_filter.mp hb
    exact ⟨hb,mem_filter.mpr ⟨pair_mem hp hh hb,hl⟩⟩)
  have h₃ := sum_le_sum (s:=A) (f:=fun _ => (4:ℕ)) (fun _ h =>
    row hk hn (mem_filter.mp h).1 (mem_filter.mp h).2)
  rw [sum_const,smul_eq_mul,sum_add_distrib,sum_add_distrib,←mul_sum] at h₃
  unfold A at hc h₃ he
  unfold H
  linarith only [hc,h₁,h₂,h₃,he]

#print axioms pair_mem
#print axioms count_bound
end GN53.ChenProbe


