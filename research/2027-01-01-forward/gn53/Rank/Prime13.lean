import Loss13
import Count13
namespace GN53.Sweep
open Real Finset Filter GN53.Packets GN53.Packets.Slice.Front GN53.Packets.Chen
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_apply_prime)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

def trueRows (k n : ℕ) := (sift k n).filter fun p => (n-p).Prime

variable {k n : ℕ}

lemma interior (hk : 10000000000≤k) (hn : 2^k≤n) (hu : n<2*2^k)
    {p : ℕ} (hp : p∈sift k n) :
    p∈Arc.window k ∧ (9999/10000)*log n ≤ log p ∧
      (9999/10000)*log n ≤ log (n-p:ℕ) := by
  obtain ⟨hl,_,h₀,_⟩ := logs hk hn hu
  obtain ⟨hd,_⟩ := size_nat hk hn hu
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp (mem_filter.mp hp).1
  have h₃ := (arithmetic (k:=k) (by omega)).2.2
  have h₄ : 16*len k ≤ 2^k :=
    (Nat.mul_le_mul_right (len k) (by omega : 16≤16*(k+1))).trans h₃
  have eq : 9999/10000*log n ≤ log (4*len k:ℕ) := by linarith only [hl,h₀]
  exact ⟨mem_Ico.mpr ⟨by omega,by omega⟩,
    eq.trans (log_le_log (by positivity) (by exact_mod_cast h₁.le)),
    eq.trans (log_le_log (by positivity) (by exact_mod_cast (show 4*len k≤n-p by omega)))⟩

lemma bound_prime (hk : 10000000000≤k) (hn : 2^k≤n) (hu : n<2*2^k) :
    ((trueRows k n).card:ℝ)*(log n)^2 ≤ 4*Arc.convolution k n := by
  have hs : trueRows k n ⊆ Arc.window k :=
    fun p hp => (interior hk hn hu (mem_filter.mp hp).1).1
  unfold Arc.convolution
  have h := sum_le_sum_of_subset_of_nonneg (f:=fun p => vonMangoldt p * vonMangoldt (n-p))
    hs (fun _ _ _ => mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by norm_num))
  rw [mul_sum,←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro p hp
  obtain ⟨hs,hq⟩ := mem_filter.mp hp
  have hpr := (mem_filter.mp hs).2.1
  rw [vonMangoldt_apply_prime hpr,vonMangoldt_apply_prime hq]
  obtain ⟨_,hp',hq'⟩ := interior hk hn hu hs
  have hl := (logs hk hn hu).1
  have h₁ : log n ≤ 2*log p := by linarith
  have h₂ : log n ≤ 2*log (n-p:ℕ) := by linarith
  rw [sq]
  exact (mul_le_mul h₁ h₂ hl.le (hl.le.trans h₁)).trans_eq (by ring)

lemma count_sift {M : ℝ} (hk : 10000000000≤k) (hn : 2^k≤n) (hu : n<2*2^k)
    (hp : 0≤M) (hmain : (len k:ℝ)*log n ≤ 128*((k:ℝ)+1)^2*M)
    (hs : 9698/10000*M≤log n*(sift k n).card) (hf : ¬target k n) :
    965/1000*M < ∑ a∈cof n,flow k n a := by
  have hl := (logs hk hn hu).1
  have h₀ := tiny hk hn hu hmain hf
  have h₁ : 250*log n*(trueRows k n).card<M := by
    apply lt_of_mul_lt_mul_right _ hl.le
    linarith only [h₀,bound_prime hk hn hu]
  have h₂ : (trueRows k n).card+(solid k n).card=(sift k n).card :=
    card_filter_add_card_filter_not (s:=sift k n) (fun p => (n-p).Prime)
  have h₃ : ((trueRows k n).card:ℝ)+(solid k n).card=(sift k n).card := by exact_mod_cast h₂
  rw [identity hl]
  have hlow (p : ℕ) (h : p∈solid k n) :=
    (interior hk hn hu (mem_filter.mp h).1).2.2
  refine lt_of_lt_of_le ?_ (sum_le_sum hlow)
  rw [sum_const,nsmul_eq_mul]
  linarith only [hp,h₁,hs,congrArg (fun t:ℝ => log n*t) h₃]

#print axioms interior
#print axioms bound_prime
#print axioms count_sift
end
end GN53.Sweep
