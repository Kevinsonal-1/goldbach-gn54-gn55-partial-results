import Probe
open Finset Filter Real GN53.Packets GN53.Packets.Slice.Front
open AnalyticNumberTheory.ExponentialSums
open scoped Classical ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt
noncomputable section
namespace GN53.ChenProbe
set_option maxHeartbeats 2400000

def c (U d : ℕ) := moebiusTrunc U d
def j (U d : ℕ) := -(c U d * log d) - vaughanTypeICoeff U U d
def localRate (n d : ℕ) : ℝ := if n.Coprime d then (d.totient:ℝ)⁻¹ else 0
def proj (n U : ℕ) (w : ℕ → ℝ) := ∑ d ∈ Icc 1 (U*U), localRate n d * w d

def dev (k n d : ℕ) (f : ℕ → ℝ) :=
  evalSum k n (fun m => if d ∣ m then f m else 0) - localRate n d * evalSum k n f
def err (k n U : ℕ) (f : ℕ → ℝ) := ∑ d ∈ Icc 1 (U*U), |dev k n d f|
def lgt (m : ℕ) := log m
def ones (_ : ℕ) := (1:ℝ)
def center (k n U : ℕ) :=
  proj n U (c U)*evalSum k n lgt + proj n U (j U)*evalSum k n ones
def cost (k n U : ℕ) := err k n U lgt + 2*log (U*U:ℕ)*err k n U ones

lemma restricted {m U : ℕ} (hm : 0 < m) (hu : 1 ≤ U) :
    first U U m = ∑ d ∈ Icc 1 (U*U),
      (c U d * (if d ∣ m then lgt m else 0) + j U d * (if d ∣ m then ones m else 0)) := by
  let f := fun d => moebiusTrunc U d * log (m/d:ℕ) - vaughanTypeICoeff U U d
  have he : (Icc 1 (U*U)).filter (fun d => d ∣ m) ⊆ m.divisors :=
    fun _ h => Nat.mem_divisors.mpr ⟨(mem_filter.mp h).2,hm.ne'⟩
  have h : ∑ d ∈ (Icc 1 (U*U)).filter (fun d => d ∣ m), f d = first U U m := by
    apply sum_subset he
    intro d hd ht
    have hp := Nat.pos_of_mem_divisors hd
    have hl : U*U < d := by
      by_contra! hh
      exact ht (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp,hh⟩,(Nat.mem_divisors.mp hd).1⟩)
    obtain ⟨ha,hb⟩ := short hu hl
    simp only [f,ha,hb,zero_mul,sub_zero]
  rw [←h,sum_filter]
  apply sum_congr rfl
  intro d hd
  by_cases hdiv : d ∣ m
  · have hp : 0 < (d:ℝ) := by exact_mod_cast (mem_Icc.mp hd).1
    have hm' : (0:ℝ) < m := by exact_mod_cast hm
    unfold f lgt j c ones
    rw [ite_eq_left hdiv,ite_eq_left hdiv,ite_eq_left hdiv,Nat.cast_div hdiv hp.ne',
      log_div hm'.ne' hp.ne']
    ring
  simp [hdiv]

lemma identity (k n : ℕ) {U : ℕ} (hu : 1 ≤ U) :
    evalSum k n (first U U) - center k n U =
    ∑ d ∈ Icc 1 (U*U), (c U d * dev k n d lgt + j U d * dev k n d ones) := by
  have hh : evalSum k n (first U U) = ∑ d ∈ Icc 1 (U*U),
      (c U d * evalSum k n (fun m => if d ∣ m then lgt m else 0) +
       j U d * evalSum k n (fun m => if d ∣ m then ones m else 0)) := by
    unfold evalSum
    simp only [mul_sum,←sum_add_distrib]
    rw [sum_comm]
    apply sum_congr rfl
    intro x hx
    have hp : 0 < rest n x := lt_of_le_of_lt (Nat.zero_le _) (mem_filter.mp hx).2.2.2.2.2.1
    rw [restricted hp hu,mul_sum]
    apply sum_congr rfl
    intro d _
    ring
  rw [hh,center,proj,proj,sum_mul,sum_mul,←sum_add_distrib,←sum_sub_distrib]
  apply sum_congr rfl
  intro d _
  unfold dev
  ring

lemma typeI_bound (k n : ℕ) {U : ℕ} (hu : 1 ≤ U) :
    |evalSum k n (first U U) - center k n U| ≤ cost k n U := by
  rw [identity _ _ hu,cost,err,err,mul_sum,←sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro d hd
  have hc : |c U d| ≤ 1 := by
    unfold c
    rw [moebiusTrunc_apply]
    split
    · exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=d))
    norm_num
  obtain ⟨hd₁,hd₂⟩ := mem_Icc.mp hd
  have hl : 0 ≤ log d := log_nonneg (by exact_mod_cast hd₁)
  have hj : |j U d| ≤ 2*log (U*U:ℕ) := by
    unfold j
    refine (abs_sub _ _).trans ?_
    rw [abs_neg,abs_mul,abs_of_nonneg hl]
    have hh := log_le_log (by exact_mod_cast hd₁) (Nat.cast_le.mpr hd₂)
    linarith only [hh,mul_le_of_le_one_left hl hc,abs_vaughanTypeICoeff_le_log U U d]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) hc)
    (mul_le_mul_of_nonneg_right hj (abs_nonneg _))

theorem residual_pressure :
    ∀ᶠ k : ℕ in atTop, ∀ n z : ℕ, 2^k ≤ n → n < 2*2^k → Even n →
    (∀ l : ℕ, l ≤ z ↔ l^8<n) → ¬ GN53.target k n →
    center k n (splitAt k) + cost k n (splitAt k) ≤ 251/100*main k n z →
    35/1000*main k n z < evalSum k n (second (splitAt k) (splitAt k)) := by
  filter_upwards [tails_pressure,eventually_ge_atTop (10000000000:ℕ)] with k h hk n z hn hu he hz hf hi
  apply h n z hn hu he hz hf
  have hh := (abs_le.mp (typeI_bound k n (levels hk).1.le)).2
  linarith only [hh,hi]

#print axioms restricted
#print axioms identity
#print axioms typeI_bound
#print axioms residual_pressure
end GN53.ChenProbe
