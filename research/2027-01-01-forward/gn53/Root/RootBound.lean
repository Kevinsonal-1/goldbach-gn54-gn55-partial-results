import RootMass
namespace GN53.Slots.Energy
open Finset Real Input.CentralSelberg
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
variable {B : Roots} {P Q U : Finset ℕ} {Y R a p n b D : ℕ}

def loss (Y : ℕ) (P : Finset ℕ) := ∏ p∈Y.primesLE \ P, (1-(p:ℝ)⁻¹)

lemma unit_pos (hp : p.Prime) : 0 < 1-(p:ℝ)⁻¹ :=
  sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))

lemma local_lower (hb : valid B p) (ha : (B p).card = a) :
    ((1-(p:ℝ)⁻¹)⁻¹)^a ≤ 1+wt B p := by
  have hp := hb.1
  have hh := hb.2.2
  have hpos := hp.pos
  have hd : 0 < (p:ℝ) - (B p).card := sub_pos.mpr
    (by exact_mod_cast (show (B p).card < p by omega))
  have hpr : 0 < (p:ℝ) := by positivity
  have hu := unit_pos hp
  have hv : 0 ≤ 1+wt B p := add_nonneg zero_le_one (wt_bounds hb).1
  rw [inv_pow,inv_eq_one_div]
  apply (div_le_iff₀ (pow_pos hu a)).mpr
  have he : (1 + wt B p) * (1 + a * (-(p:ℝ)⁻¹)) = 1 := by
    unfold wt
    rw [ha] at hd ⊢
    field_simp
    ring
  refine he.ge.trans (mul_le_mul_of_nonneg_left ?_ hv)
  simpa only [sub_eq_add_neg] using one_add_mul_le_pow
    (show (-2:ℝ) ≤ -(p:ℝ)⁻¹ by linarith) a

theorem mass_lower (hb : ∀ p∈P, valid B p)
    (hp : P ⊆ Y.primesLE) (ha : ∀ p∈P, (B p).card = a) :
    (log ((Y:ℝ)+1) * loss Y P)^a ≤ mass B P := by
  have hd : 0 < loss Y P := prod_pos fun p i =>
    unit_pos (Nat.prime_of_mem_primesLE (mem_sdiff.mp i).1)
  have hx := mul_le_mul_of_nonneg_right (harmonic_product Y) hd.le
  have he : (∏ p∈Y.primesLE, (1-(p:ℝ)⁻¹)⁻¹) =
      (loss Y P)⁻¹ * ∏ p∈P, (1-(p:ℝ)⁻¹)⁻¹ := by
    unfold loss
    rw [←prod_inv_distrib]
    exact (prod_sdiff hp).symm
  rw [he,mul_right_comm,inv_mul_cancel₀ hd.ne',one_mul] at hx
  have h0 : 0 ≤ log ((Y:ℝ)+1) * loss Y P :=
    mul_nonneg (log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) Y])) hd.le
  refine (pow_le_pow_left₀ h0 hx a).trans ?_
  rw [←prod_pow]
  exact prod_le_prod₀ (fun p i => pow_nonneg (inv_nonneg.mpr (unit_pos (hb p i).1).le) _)
    (fun p i => local_lower (hb p i) (ha p i))

theorem shifted_upper
    (hq : ∀ y∈Q, eligible n y) (hp : P ⊆ Y.primesLE)
    (ha : ∀ p∈P, (roots n b U p).card = a)
    (hs : ∀ p∈P, 2*a ≤ p ∧ p<b ∧ p^8<n)
    (hy : 1 ≤ Y) (hr : 1 < R) (hcut : 8*(a:ℝ)*log Y ≤ log R) :
    ((starts Q U b D).card:ℝ) ≤
      (4/3)*D / (log ((Y:ℝ)+1) * loss Y P)^a + (R:ℝ)^4 := by
  have hb : ∀ p∈P, valid (roots n b U) p := fun p i =>
    ⟨Nat.prime_of_mem_primesLE (hp i),filter_subset _ _,by rw [ha p i];exact (hs p i).1⟩
  have hg := retained_mass hb hp (fun p i => (ha p i).le) hy hr hcut
  have hl := mass_lower hb hp ha
  have ht := G_one hb hr.le
  have hu : 0 < loss Y P := prod_pos fun p i =>
    unit_pos (Nat.prime_of_mem_primesLE (mem_sdiff.mp i).1)
  have hx : 0 < log ((Y:ℝ)+1) := log_pos (by
    have : 0 < (Y:ℝ) := by exact_mod_cast hy
    linarith)
  have hg' : 0 < G (roots n b U) P R := zero_lt_one.trans_le ht
  refine (fixed_shifts hr.le hq (P:=P) (fun p i =>
    ⟨(hb p i).1,(hs p i).2.1,(hs p i).2.2,(hb p i).2.2⟩)).trans (add_le_add ?_ ?_)
  · apply (div_le_div_iff₀ hg' (by positivity)).mpr
    linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg D),
      mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg D)]
  exact div_le_self (by positivity) (one_le_pow₀ ht)

#print axioms mass_lower
#print axioms shifted_upper
end
end GN53.Slots.Energy
