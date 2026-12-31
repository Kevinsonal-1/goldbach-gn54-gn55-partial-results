import Power
open Finset Real Filter GN53.Packets
open scoped Classical
noncomputable section
namespace GN53.ChenMean
set_option maxHeartbeats 1650000

def cut (k : ℕ) := 2^(k/4-1)
def top (k n : ℕ) := n-4*len k-1
def low (k n : ℕ) := n-5*len k-1

lemma scale {k n : ℕ} (hk : 2200 ≤ k) (hn : 2^k ≤ n) (hu : n < 2*2^k) :
    2 ≤ cut k ∧ cut k ≤ low k n ∧ low k n ≤ top k n ∧ top k n ≤ n ∧
    n ≤ (cut k)^5 ∧ (cut k)^4 < n ∧ 8*(cut k)^3 < n ∧ n/2 ≤ low k n := by
  have hd := (arithmetic hk).2.2
  have h₁ := Nat.le_mul_of_pos_left (len k) (show 0 < k+1 by omega)
  rw [mul_assoc] at hd
  have h₂ : 16*cut k ≤ 2^k := by
    unfold cut
    rw [show (16:ℕ) = 2^4 by decide,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h₃ : 2 ≤ cut k := by
    unfold cut
    exact (Nat.le_self_pow (by omega : k/4-1 ≠ 0) 2)
  have h₄ : n ≤ (cut k)^5 := by
    refine hu.le.trans ?_
    unfold cut
    rw [←pow_succ',←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h₅ : (cut k)^4 < n := by
    refine lt_of_lt_of_le ?_ hn
    unfold cut
    rw [←pow_mul]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have h₆ : 8*(cut k)^3 < n := by
    refine lt_of_lt_of_le ?_ hn
    unfold cut
    rw [show (8:ℕ) = 2^3 by decide,←pow_mul,←pow_add]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  unfold low top
  omega

lemma support {k n i j : ℕ} (hk : 2200 ≤ k) (hn : 2^k ≤ n) (hu : n < 2*2^k)
    (hi : Wide n i) (hi' : i^3 < n^2) (hb : n-5*len k ≤ i*j) :
    cut k < i ∧ cut k < j := by
  obtain ⟨_,_,_,_,_,h₁,h₂,h₃⟩ := scale hk hn hu
  obtain ⟨r,b,_,_,hr,hrb,hi⟩ := hi
  constructor
  · by_contra! h
    have he : r^8 ≤ i^4 := by
      rw [show r^8=(r*r)^4 by ring,hi]
      exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hrb) 4
    exact h₁.not_ge ((hr.trans he).trans (Nat.pow_le_pow_left h 4))
  by_contra! h
  have hx : n ≤ 2*(i*j) := by unfold low at h₃; omega
  have ht := Nat.pow_le_pow_left hx 3
  have hh := Nat.mul_le_mul hi'.le (Nat.pow_le_pow_left h 3)
  have hg := Nat.mul_lt_mul_of_pos_left h₂ (show 0 < n^2 by have : 0 < n := by omega
                                                            positivity)
  linarith only [ht,hh,hg]

theorem gn53_bv (A : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, 2^k ≤ n → n < 2*2^k →
    ∀ Q : ℕ, 1 ≤ Q → (log n)^(A+8)*Q ≤ √((n/2:ℕ):ℝ) →
    ∀ a : ℕ → ℂ, (∀ i, ‖a i‖ ≤ 1) → (∀ i, a i ≠ 0 → Wide n i) →
    ∑ q ∈ Icc 1 Q with n.Coprime q,
      ‖(ap a (top k n) (cut k) q n - ap a (low k n) (cut k) q n) -
        (q.totient:ℂ)⁻¹ * (actualMass a (top k n) (cut k) - actualMass a (low k n) (cut k))‖ ≤
        C*n/(log n)^A := by
  obtain ⟨C,hC,h⟩ := chen_bv A
  refine ⟨C*5^A,by positivity,?_⟩
  have ht : Tendsto (fun k => (cut k:ℝ)) atTop atTop := by
    apply (tendsto_natCast_atTop_atTop (R:=ℝ)).comp
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (4*b+4)] with k hk
    exact le_trans (show b ≤ k/4-1 by omega) Nat.lt_two_pow_self.le
  have hl := Real.tendsto_log_atTop.comp ht
  have he := (isLittleO_log_rpow_rpow_atTop ((3*(A+8):ℕ):ℝ)
    (by norm_num : (0:ℝ)<1)).tendsto_div_nhds_zero
  filter_upwards [eventually_ge_atTop (2200:ℕ),hl.eventually_ge_atTop 1,
    ht.eventually (he.eventually (gt_mem_nhds zero_lt_one))] with k hk hL hE n hn hu Q hq hQ a ha hm
  obtain ⟨h₀,hy,hx,h₁,h₂,_,_,hy'⟩ := scale hk hn hu
  have hp : 0 < (cut k:ℝ) := by exact_mod_cast (by omega : 0 < cut k)
  change 1 ≤ log (cut k) at hL
  change log (cut k) ^ ((3*(A+8):ℕ):ℝ) / (cut k:ℝ)^(1:ℝ) < 1 at hE
  rw [Real.rpow_one,Real.rpow_natCast,div_lt_one hp,mul_comm 3,pow_mul] at hE
  let z := 2^(k/9)
  let R := (log (cut k))^(A+8)
  have hr : 1 ≤ R := one_le_pow₀ hL
  have hz : z^8 < n := by
    refine lt_of_lt_of_le ?_ hn
    unfold z
    rw [←pow_mul]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have hzr : R ≤ z := by
    have hz' : cut k ≤ z^3 := by
      unfold cut z
      rw [←pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact le_of_pow_le_pow_left₀ (by decide : (3:ℕ)≠0) (by positivity) (hE.le.trans (by exact_mod_cast hz'))
  have hR : R^2 ≤ cut k := (pow_le_pow_right₀ hr (by decide : 2 ≤ 3)).trans hE.le
  have hL' := log_le_log hp (by exact_mod_cast hy.trans (hx.trans h₁) : (cut k:ℝ) ≤ n)
  have hq' : R*Q ≤ √((low k n:ℕ):ℝ) :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith : 0 ≤ log (cut k)) hL' _)
      (Nat.cast_nonneg Q)).trans (hQ.trans (sqrt_le_sqrt (Nat.cast_le.mpr hy')))
  refine (h h₀ hL hy hx (h₁.trans h₂) hq hq' (by unfold z; positivity) hz hzr hR a ha hm).trans ?_
  have hp' : 0 < (n:ℝ) := hp.trans_le (by exact_mod_cast hy.trans (hx.trans h₁))
  have hcap := log_le_log hp' (by exact_mod_cast h₂ : (n:ℝ) ≤ (cut k:ℝ)^5)
  rw [log_pow] at hcap
  norm_num at hcap
  have h₃ := pow_le_pow_left₀ (by linarith : 0 ≤ log n) hcap A
  rw [mul_pow] at h₃
  have hv : 0 < log (cut k) := by linarith
  have hv' : 0 < log n := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h₄ := mul_le_mul (Nat.cast_le.mpr h₁ : (top k n:ℝ) ≤ n) h₃
    (by positivity) (by positivity)
  linarith only [mul_le_mul_of_nonneg_left h₄ hC.le]

#print axioms scale
#print axioms support
#print axioms gn53_bv
end GN53.ChenMean
