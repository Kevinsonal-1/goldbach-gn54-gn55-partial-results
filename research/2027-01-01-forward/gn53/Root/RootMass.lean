import FixedShifts
import RootEuler
/- The logarithmic tail argument adapts CentralSelberg.retained from
   FixedEvenGoldbachMultipleIntervalUpperSieve to a nonconstant root count
   and a subset of the primes. See RootEuler for source and attribution. -/
namespace GN53.Slots.Energy
open Finset Real Input.CentralSelberg
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
variable {B : Roots} {P : Finset ℕ} {Y R a p : ℕ}
def mass (B : Roots) (P : Finset ℕ) := ∏ p∈P, (1+wt B p)

lemma wt_ratio (h : valid B p) : wt B p / (1+wt B p) = (B p).card/(p:ℝ) := by
  have h1 := (wt_bounds h).1
  have h2 : 0 < 1+wt B p := by linarith
  obtain ⟨hp,_,hh⟩ := h
  have hpos := hp.pos
  have hd : 0 < (p:ℝ) - (B p).card := sub_pos.mpr
    (by exact_mod_cast (show (B p).card < p by omega))
  have hpr : 0 < (p:ℝ) := by exact_mod_cast hpos
  apply (div_eq_iff h2.ne').mpr
  unfold wt
  field_simp
  ring

theorem retained_mass (hb : ∀ p∈P, valid B p)
    (hp : P ⊆ Y.primesLE) (ha : ∀ p∈P, (B p).card ≤ a)
    (hy : 1 ≤ Y) (hr : 1 < R) (hcut : 8*(a:ℝ)*log Y ≤ log R) :
    3*mass B P ≤ 4*G B P R := by
  have hw (s : Finset ℕ) (hs : s∈P.powerset) : 0 ≤ weight B s :=
    prod_nonneg (fun p i => (wt_bounds (hb p (mem_powerset.mp hs i))).1)
  have ht : ∑ s∈P.powerset, weight B s = mass B P := (prod_one_add _).symm
  have hm : 0 ≤ mass B P := ht ▸ sum_nonneg hw
  have hlog (s : Finset ℕ) (hs : s∈P.powerset) :
      log (period s) = ∑ p∈s, log (p:ℝ) := by
    unfold period
    rw [Nat.cast_prod,Real.log_prod]
    intro p i
    exact_mod_cast (hb p (mem_powerset.mp hs i)).1.ne_zero
  have hh : (∑ p∈P, wt B p/(1+wt B p)*log p) ≤ log R / 4 := by
    calc
      _ ≤ ∑ p∈P, (a:ℝ)*(log p/p) := by
        refine sum_le_sum fun p i => ?_
        rw [wt_ratio (hb p i),div_mul_eq_mul_div,←mul_div_assoc]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (ha p i)) (log_nonneg (by exact_mod_cast (hb p i).1.one_le))) (by positivity)
      _ ≤ ∑ p∈Y.primesLE, (a:ℝ)*(log p/p) := by
        refine sum_le_sum_of_subset_of_nonneg hp fun p i _ => ?_
        have hl := log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE i).one_le : (1:ℝ) ≤ p)
        positivity
      _ ≤ _ := by
        rw [←mul_sum]
        linarith only [hcut,mul_le_mul_of_nonneg_left (weighted_harmonic Y hy)
          (Nat.cast_nonneg (α:=ℝ) a)]
  have moment : ∑ s∈P.powerset, weight B s * log (period s) ≤ mass B P * (log R/4) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hh hm)
    have h := powerset_moment P (wt B) (fun p => log (p:ℝ))
      (fun p i => (wt_bounds (hb p i)).1)
    refine le_of_eq (Eq.trans ?_ h)
    exact sum_congr rfl fun s hs => by rw [hlog s hs]; rfl
  have tail (s : Finset ℕ) (hs : s∈P.powerset) :
      (if R < period s then weight B s else 0)*log R ≤ weight B s*log (period s) := by
    have hpos : 0 < period s := prod_pos fun p i => (hb p (mem_powerset.mp hs i)).1.pos
    split
    · rename_i h
      exact mul_le_mul_of_nonneg_left (log_le_log (by positivity)
        (by exact_mod_cast h.le)) (hw _ hs)
    rw [zero_mul]
    exact mul_nonneg (hw _ hs) (log_nonneg (by exact_mod_cast hpos))
  have hd : (∑ s∈P.powerset, if R < period s then weight B s else 0) =
      mass B P - G B P R := by
    unfold G cuts
    rw [←ht,sum_filter,←sum_sub_distrib]
    refine sum_congr rfl fun s _ => ?_
    by_cases h : period s ≤ R
    · simp [h,not_lt.mpr h]
    simp [h,lt_of_not_ge h]
  have hx := (sum_le_sum tail).trans moment
  rw [←sum_mul,hd] at hx
  apply le_of_mul_le_mul_right _ (log_pos (by exact_mod_cast hr : (1:ℝ)<R))
  linarith only [hx]

#print axioms retained_mass
end
end GN53.Slots.Energy

