import Star
set_option autoImplicit false
noncomputable section
namespace Chord
open Finset

def jump (f g : ℕ × ℕ → ℝ) (z : ℕ × ℕ) := (max 0 (g z - f z))^2

lemma deficit_transfer (μ : ℝ) {ρ : ℝ} (hr : 0 ≤ ρ) (hr' : ρ ≤ 1)
    (f g : ℕ × ℕ → ℝ) (z : ℕ × ℕ) :
    ρ*(1-ρ)*deficit μ f z ≤ (1-ρ)*deficit μ g z + ρ*jump f g z := by
  let a := max 0 (μ - g z)
  let b := max 0 (g z - f z)
  have h : max 0 (μ - f z) ≤ a+b := by
    apply max_le (add_nonneg (le_max_left _ _) (le_max_left _ _))
    exact (show μ - f z = μ - g z + (g z - f z) by ring).le.trans
      (add_le_add (le_max_right _ _) (le_max_right _ _))
  calc
    _ ≤ ρ*(1-ρ)*(a+b)^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (le_max_left _ _) h _) (mul_nonneg hr (sub_nonneg.mpr hr'))
    _ ≤ (1-ρ)*a^2 + ρ*b^2 := by nlinarith only [sq_nonneg ((1-ρ)*a - ρ*b)]

def globalLoss (d : ℕ) (A : Finset ℕ) (μ : ℝ) (f : ℕ → ℕ × ℕ → ℝ) :=
  ∑ k ∈ A, ∑ z ∈ grid d, deficit μ (f k) z

def rise (d n t : ℕ) (A : Finset ℕ) (f : ℕ → ℕ × ℕ → ℝ) :=
  ∑ k ∈ A, ∑ z ∈ incident d t, jump (f n) (f k) z

theorem isolated_rise {d n : ℕ} (hd : 2 ≤ d) (hbad : ¬Cuts d (labels n))
    {μ L : ℝ} (hl : 0 ≤ L) (hm : L ≤ μ) {f : ℕ → ℕ × ℕ → ℝ}
    (hf : ∀ z ∈ grid d, f n z ≤ L * wt d n z) :
    ∃ t < 2*d, ∀ A : Finset ℕ, ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1 →
      (A.card:ℝ)*(ρ*(1-ρ)*(budget d * (μ-L)^2)) ≤
        (1-ρ)*globalLoss d A μ f + ρ*rise d n t A f := by
  obtain ⟨U,hu,hw⟩ := cuts_failure hd hbad
  obtain ⟨t,ht,hs⟩ := star_deficit hd hu hw hl hm hf
  refine ⟨t,ht,?_⟩
  intro A ρ hr hr'
  have h0 := sub_nonneg.mpr hr'
  unfold globalLoss rise
  rw [mul_sum,mul_sum,← sum_add_distrib,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro k _
  calc
    _ ≤ ρ*(1-ρ)*∑ z ∈ incident d t, deficit μ (f n) z :=
      mul_le_mul_of_nonneg_left hs (mul_nonneg hr h0)
    _ ≤ (1-ρ)*(∑ z ∈ incident d t, deficit μ (f k) z) +
        ρ*(∑ z ∈ incident d t, jump (f n) (f k) z) := by
      rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
      exact sum_le_sum (fun z _ => deficit_transfer μ hr hr' _ _ z)
    _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)) h0) _

theorem original_local_rise
    (h : ∀ n : ℕ, 65536 ≤ n → Even n →
      ∃ (μ L : ℝ) (f : ℕ → ℕ × ℕ → ℝ), 0 ≤ L ∧ L ≤ μ ∧
        (∀ z ∈ grid (dim n), f n z ≤ L * wt (dim n) n z) ∧
        ∀ t < 2*dim n, ∃ (A : Finset ℕ) (ρ : ℝ), 0 ≤ ρ ∧ ρ ≤ 1 ∧
          (1-ρ)*globalLoss (dim n) A μ f + ρ*rise (dim n) n t A f <
            (A.card:ℝ)*(ρ*(1-ρ)*(budget (dim n) * (μ-L)^2))) : Original := by
  apply original_iff_arithmetic.mpr
  intro n hn he
  obtain ⟨μ,L,f,hl,hm,hf,hg⟩ := h n hn he
  have hd : 2 ≤ dim n := (by decide : 2 ≤ 16).trans (dim_ge hn)
  by_contra hbad
  obtain ⟨t,ht,hs⟩ := isolated_rise hd hbad hl hm hf
  obtain ⟨A,ρ,hr,hr',hb⟩ := hg t ht
  exact hb.not_ge (hs A ρ hr hr')
#print axioms isolated_rise
#print axioms original_local_rise
end Chord

