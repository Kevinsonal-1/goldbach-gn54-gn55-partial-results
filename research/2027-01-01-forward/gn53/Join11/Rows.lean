import Weight
import Switch11
import TripleSupply
open Finset Real Filter GN53.Packets GN53.Packets.Slice Barycenter.BV Barycenter.Sifting
open scoped Classical ArithmeticFunction.vonMangoldt
noncomputable section
namespace GN53.ChenMean
set_option maxHeartbeats 1900000

def floorJ (k n i : ℕ) := max (cut k) ((n-5*len k)/i)

def side (k n : ℕ) (L : ℝ) (P : Prop) (i : ℕ) :=
  if Mark n i P then L / (16*log (floorJ k n i)) else 0

def coeff (k n : ℕ) (L : ℝ) (i : ℕ) := side k n L True i + 2*side k n L False i

lemma broad {n i : ℕ} {P : Prop} (h : Mark n i P) : Wide n i := by
  obtain ⟨r,b,hm,hi,_⟩ := h
  exact ⟨r,b,hm.1,hm.2.1,hm.2.2.1,hm.2.2.2.1,hi⟩

lemma coeff_support (k n : ℕ) (L : ℝ) (i : ℕ) (h : coeff k n L i ≠ 0) : Wide n i := by
  by_contra he
  have h' (P : Prop) : ¬Mark n i P := fun hm => he (broad hm)
  simp [coeff,side,h'] at h

variable {k n i j : ℕ} {L : ℝ}
lemma log_floorJ (hk : 2200 ≤ k) (hn : 2^k ≤ n) (hu : n < 2*2^k) (i : ℕ) :
    0 < log (floorJ k n i) ∧ log n ≤ 5*log (floorJ k n i) := by
  obtain ⟨h₀,_,_,_,h₁,_⟩ := scale hk hn hu
  have ht : cut k ≤ floorJ k n i := le_max_left _ _
  have hh : n ≤ (floorJ k n i)^5 := h₁.trans (Nat.pow_le_pow_left ht _)
  have hl := log_le_log (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast hh :
    (n:ℝ) ≤ (floorJ k n i:ℝ)^5)
  rw [log_pow,Nat.cast_ofNat] at hl
  exact ⟨log_pos (by exact_mod_cast (by omega : 1 < floorJ k n i)),hl⟩

lemma side_small (hk : 2200 ≤ k) (hn : 2^k ≤ n) (hu : n < 2*2^k)
    (hl : 0 ≤ L) (hl' : L ≤ log n) (P : Prop) (i : ℕ) :
    0 ≤ side k n L P i ∧ side k n L P i ≤ 5/16 := by
  obtain ⟨hp,hh⟩ := log_floorJ hk hn hu i
  unfold side
  split
  · exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by linarith)⟩
  norm_num

lemma bounded (hk : 2200 ≤ k) (hn : 2^k ≤ n) (hu : n < 2*2^k)
    (hl : 0 ≤ L) (hl' : L ≤ log n) (i : ℕ) : coeff k n L i ∈ Set.Icc (0:ℝ) 1 := by
  have h := side_small hk hn hu hl hl' True i
  have h' := side_small hk hn hu hl hl' False i
  unfold coeff
  constructor <;> linarith

def amplify (M : Data) : Data :=
  {M with mass := 16*M.mass, E := fun d => 16*M.E d, f := fun i => 16*M.f i}

lemma lift_ready {M : Data} (h : Ready M) : Ready (amplify M) := by
  refine ⟨mul_nonneg (by norm_num) h.1,fun i => mul_nonneg (by norm_num) (h.2.1 i),
    fun d => mul_nonneg (by norm_num) (h.2.2.1 d),?_⟩
  intro d r hd hD hr
  have he : dif (amplify M) ∅ d r = 16*dif M ∅ d r := by
    simp only [dif,actual,base,amplify,prod_empty,←mul_sum]
    ring
  rw [he,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<16)]
  exact mul_le_mul_of_nonneg_left (h.2.2.2 d r hd hD hr) (by norm_num)

lemma lift_remain (M : Data) (S : Finset ℕ) : remain (amplify M) S 1 = 16*remain M S 1 := by
  unfold remain
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

def chenData (k n Q : ℕ) (L : ℝ) :=
  amplify (model (coeff k n L) (top k n) (low k n) (cut k) Q (roots n n))

theorem input :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, 2^k ≤ n → n < 2*2^k →
    ∀ Q : ℕ, 1 ≤ Q → (log n)^55*Q ≤ √((n/2:ℕ):ℝ) →
    ∀ L : ℝ, 0 ≤ L → L ≤ log n → ∀ t ≤ n,
    Ready (chenData k n Q L) ∧
    remain (chenData k n Q L) t.primesLE 1 * (log n)^6 ≤ 16*n := by
  filter_upwards [weighted_bv,eventually_ge_atTop (2200:ℕ)] with k h hk n hn hu Q hq hQ L hl hl' t ht
  obtain ⟨hr,he⟩ := h n hn hu Q hq hQ _ (bounded hk hn hu hl hl') (coeff_support k n L) (roots n n) t ht
  refine ⟨lift_ready hr,?_⟩
  rw [chenData,lift_remain,mul_assoc]
  exact mul_le_mul_of_nonneg_left he (by norm_num)

lemma good {Q t : ℕ} (hn : Even n) (k : ℕ) (L : ℝ) : sharp (chenData k n Q L) t.primesLE := by
  have he := Nat.even_iff.mp hn
  have hv := (works he he (Or.inr rfl) 0 0 Q t).1
  exact ⟨hv,fun i hi => rate_prime (hv i hi).1 (Barycenter.BV.Dynamic.Rich.single n i)⟩

#print axioms bounded
#print axioms input
#print axioms good
end GN53.ChenMean

