import Debit14
namespace GN53.Narrow
open Real Finset Filter GN53.Packets GN53.Packets.Chen GN53.Packets.Slice GN53.Packets.Slice.Front GN53.ChenGrid
open Barycenter.BV
open Barycenter.BV.Dynamic.Cut (depth)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
variable {k n z a b i : ℕ}

open GN53.Sweep (cof columns flow)
def lowPart (k n a : ℕ) := (columns k n a).filter fun b => b^4<n
def highPart (k n a : ℕ) := (columns k n a).filter fun b => ¬b^4<n
def keepFlow (k n a : ℕ) := ∑ b∈highPart k n a, log b
def core (n : ℕ) := (cof n).filter fun a => levelBin n a < 18432

lemma sweep_small (hk : 2200≤k) (hu : n<2*2^k) :
    ∑ a∈cof n,∑ b∈lowPart k n a,log b ≤ ∑ b∈smallB n,tax k n b := by
  have hh (b : ℕ) (_hb : b∈smallB n) :
      tax k n b=∑ _∈hits k n b,log b := by rw [tax,sum_const,nsmul_eq_mul]
  rw [sum_congr rfl hh,sum_sigma',sum_sigma']
  let f : (Σ _ : ℕ,ℕ) → (Σ _ : ℕ,ℕ) := fun x => ⟨x.2,n-x.1*x.2⟩
  let g : (Σ _ : ℕ,ℕ) → (Σ _ : ℕ,ℕ) := fun y => ⟨(n-y.2)/y.1,y.1⟩
  let A := (cof n).sigma (lowPart k n)
  have hleft (x) (hx : x∈A) : g (f x)=x := by
    obtain ⟨a,b⟩ := x
    obtain ⟨ha,hb⟩ := mem_sigma.mp hx
    exact congrArg (fun y => (⟨y,b⟩ : Σ _ : ℕ,ℕ))
      (Sweep.forward ha (mem_filter.mp hb).1).2.2
  have hinj : Set.InjOn f (A:Set (Σ _ : ℕ,ℕ)) :=
    fun x hx y hy he => (hleft x hx).symm.trans ((congrArg g he).trans (hleft y hy))
  have hs : A.image f ⊆ (smallB n).sigma (hits k n) := by
    intro y hy
    obtain ⟨⟨a,b⟩,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨ha,hb⟩ := mem_sigma.mp hx
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hb
    exact mem_sigma.mpr (assign hk hu ha h₁ h₂)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=fun y => log y.1) hs ?_)
  · rw [sum_image hinj]
  intro y hy _
  have hp := (mem_filter.mp (mem_filter.mp (mem_filter.mp (mem_sigma.mp hy).1).1).1).2.1
  exact log_nonneg (by exact_mod_cast hp.one_lt.le)

lemma keep_idx (hl : 0<log n) (ha : a∈cof n) (hb : b∈highPart k n a) :
    levelBin n a < 18432 := by
  have hap := (mem_filter.mp ha).2.pos
  obtain ⟨h,hb'⟩ := mem_filter.mp hb
  have ht := (mem_filter.mp h).2.1
  have hr : a^4<n^3 := by
    have hm := Nat.pow_lt_pow_left ht (by decide : 4 ≠ 0)
    rw [mul_pow,pow_succ n 3] at hm
    by_contra! h₁
    exact hm.not_ge (Nat.mul_le_mul h₁ (le_of_not_gt hb'))
  have hu := log_lt_log (by positivity : (0:ℝ)<(a:ℝ)^4)
    (by exact_mod_cast hr : (a:ℝ)^4<(n:ℝ)^3)
  rw [log_pow,log_pow,Nat.cast_ofNat,Nat.cast_ofNat] at hu
  have hi := (bands hl hap.le).1
  unfold stepLog at hi
  by_contra! h₀
  have h₁ : (18432:ℝ)≤levelBin n a := by exact_mod_cast h₀
  linarith only [hi,hu,mul_le_mul_of_nonneg_right h₁ hl.le]

lemma keep_le : keepFlow k n a ≤ flow k n a := by
  apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
  exact fun b hb _ => log_nonneg
    (by exact_mod_cast (Nat.mem_primesLE.mp (mem_filter.mp hb).1).2.one_lt.le)

lemma keep_sum (hk : 2200≤k) (hu : n<2*2^k) (hl : 0<log n) :
    ∑ a∈cof n,flow k n a ≤ (∑ b∈smallB n,tax k n b)+∑ a∈core n,keepFlow k n a := by
  have he : ∑ a∈core n,keepFlow k n a = ∑ a∈cof n,keepFlow k n a := by
    apply sum_subset (filter_subset _ _)
    intro a ha h
    apply sum_eq_zero
    intro b hb
    exact (h (mem_filter.mpr ⟨ha,keep_idx hl ha hb⟩)).elim
  rw [he]
  refine le_trans ?_ (add_le_add (sweep_small hk hu) le_rfl)
  rw [←sum_add_distrib]
  exact le_of_eq (sum_congr rfl fun a _ => (sum_filter_add_sum_filter_not (columns k n a)
    (fun b => b^4<n) (fun b => log b)).symm)

#print axioms sweep_small
#print axioms keep_idx
#print axioms keep_sum
end
end GN53.Narrow
