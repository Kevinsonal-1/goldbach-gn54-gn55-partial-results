import Window
import Narrow8
-- Adapted from the logarithm comparison of Short8.low_subset and
-- Short8.deficient_polylog. Input is Narrow8.band_bound on long bands only.
namespace GN53.Slots
open Finset Filter Packets
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000

def DoublePrime (k n d : ℕ) (extra : (ℕ → ℕ) → Prop) : Prop :=
  ∃ p : ℕ → ℕ,
    (∀ i < d, 5 ≤ p i ∧ p i < 2^k/2 ∧ 4*len k < p i ∧ p i ≤ 5*len k+1 ∧
      Nat.Prime (p i) ∧ Nat.Prime (n-p i)) ∧ extra p ∧ Universal k d p

def misses (k d : ℕ) (E : (ℕ → ℕ) → Prop) :=
  (Ico (2^k) (2*2^k)).filter (fun n => Even n ∧ ¬ DoublePrime k n d E)

theorem misses_subset {k d : ℕ} {E : (ℕ → ℕ) → Prop}
    (hk : 2200 ≤ k) (sel : Selects k d E) :
    misses k d E ⊆ BulkCircle.holes (XL k) := by
  intro n hn
  obtain ⟨hi,he,hfail⟩ := mem_filter.mp hn
  have hx : n ∈ BulkCircle.target (XL k) := by
    unfold BulkCircle.target XL
    rw [show 2*(2:ℕ)^k/2 = 2^k by omega]
    exact mem_filter.mpr ⟨hi,he⟩
  let A := BulkCircle.good (XL k) n
  have hA : ∀ p ∈ A, 4*len k < p ∧ p ≤ 5*len k+1 ∧ p.Prime ∧ (n-p).Prime := by
    intro p hp
    obtain ⟨_,hl,hu,hp',hq⟩ := mem_filter.mp hp
    change p ≤ 4*len k + len k + 1 at hu
    exact ⟨hl,by omega,hp',hq⟩
  have hb : InBand k A := fun p hp => ⟨(hA p hp).1,(hA p hp).2.1⟩
  have hsmall : 49*A.card*(k+1)^2 ≤ len k := by
    by_contra! h
    have hmass : len k ≤ 150*(k+1)^2*A.card := by
      linarith only [h,Nat.zero_le (A.card*(k+1)^2)]
    obtain ⟨p,hp,hE,hg⟩ := sel A hb hmass
    apply hfail
    refine ⟨p,?_,hE,hg⟩
    intro i hi'
    obtain ⟨hl,hu⟩ := bounds hk hb (hp i hi')
    exact ⟨hl,hu,hA _ (hp i hi')⟩
  have hlog : Real.log (XL k:ℝ) ≤ 7/10*((k:ℝ)+1) := by
    unfold XL
    rw [← pow_succ',Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Nat.cast_add,Nat.cast_one]
    nlinarith [Real.log_two_lt_d9,Nat.cast_nonneg (α:=ℝ) k]
  have hpos : 0 ≤ Real.log (XL k:ℝ) := Real.log_nonneg
    (by exact_mod_cast (show 0 < XL k by unfold XL; positivity))
  refine mem_filter.mpr ⟨hx,?_⟩
  have hc : 49*((A).card:ℝ)*((k:ℝ)+1)^2 ≤ (len k:ℝ) := by
    exact_mod_cast hsmall
  change ((A).card:ℝ)*Real.log (XL k:ℝ)^2 ≤ (len k:ℝ)/100
  linarith only [hc,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos hlog 2)
    (Nat.cast_nonneg (A).card : (0:ℝ) ≤ _)]

theorem transfer_double (e : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ, 2200 ≤ K ∧ ∀ k ≥ K,
      ∀ d E, Selects k d E →
      ((misses k d E).card:ℝ) * ((k:ℝ)+1)^e ≤ C * (2:ℝ)^k := by
  obtain ⟨C,hC,hbound⟩ := BulkCircle.band_bound e
  obtain ⟨X,hX⟩ := Filter.eventually_atTop.mp hbound
  refine ⟨2^e*C*2,by positivity,max 2200 X,le_max_left _ _,?_⟩
  intro k hk d E sel
  have hk' : 2200 ≤ k := by omega
  have hu : X ≤ 2*2^k :=
    le_trans ((by omega : X ≤ k).trans (Nat.lt_two_pow_self).le) (by omega)
  have hs : misses k d E ⊆ BulkCircle.holes (2*2^k) := misses_subset hk' sel
  have hl : (k:ℝ)+1 ≤ 2*Real.log ((2*2^k:ℕ):ℝ) := by
    rw [← pow_succ',Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Nat.cast_add,Nat.cast_one]
    nlinarith [Real.log_two_gt_d9,Nat.cast_nonneg (α:=ℝ) k]
  calc
    _ ≤ ((BulkCircle.holes (2*2^k)).card:ℝ) * (2*Real.log ((2*2^k:ℕ):ℝ))^e :=
      mul_le_mul (Nat.cast_le.mpr (card_le_card hs)) (pow_le_pow_left₀ (by positivity) hl _)
        (by positivity) (by positivity)
    _ = (2:ℝ)^e * (((BulkCircle.holes (2*2^k)).card:ℝ) *
        (Real.log ((2*2^k:ℕ):ℝ))^e) := by rw [mul_pow]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (hX _ hu) (by positivity :
      (0:ℝ) ≤ 2^e)).trans_eq (by push_cast; ring)

theorem narrow_double (e : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ, 2200 ≤ K ∧ ∀ k ≥ K,
      ((misses k (depth k) (Narrow k)).card:ℝ) * ((k:ℝ)+1)^e ≤ C * (2:ℝ)^k := by
  obtain ⟨C,hC,K,hK,h⟩ := transfer_double e
  exact ⟨C,hC,K,hK,fun k hk => h k hk _ _ (narrow_selects (hK.trans hk))⟩
#print axioms narrow_double
end
end GN53.Slots

