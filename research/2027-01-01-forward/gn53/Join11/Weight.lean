import Ready
-- Subset injection and Cauchy argument adapted from Base9.BVWeight and Base9.BVCS.
open Finset Real Filter GN53.Packets Barycenter.BV Barycenter.Sifting
open scoped Classical
noncomputable section
namespace GN53.ChenMean
set_option maxHeartbeats 1800000

lemma upper_rows {a : ℕ → ℝ} (ha : ∀ i, a i ∈ Set.Icc (0:ℝ) 1)
    {n X Y U Q : ℕ} (hx : X ≤ n) (hq : Q ≤ n) (B : ℕ → Finset ℕ)
    {z : ℕ} (hn : 16 ≤ n) (hl : 1 ≤ log n) (hz : z ≤ n) :
    remain (model a X Y U Q B) z.primesLE 1 ^ 2 ≤
      (∑ q ∈ Icc 1 Q, dev a X Y U q (peak a X Y U q)) *
      (4*n*log n*(exp 544 * (log n)^32)) := by
  let e (q : ℕ) := dev a X Y U q (peak a X Y U q)
  let M := model a X Y U Q B
  let f (T : Finset ℕ) := M.E (∏ i∈T,i)
  have he : ∀ q, 0 ≤ e q := fun _ => abs_nonneg _
  have hE := (eligible ha X Y U Q B).2.2.1
  have h₁ : ∑ T∈z.primesLE.powerset, f T ≤ ∑ q∈Icc 1 Q, e q := by
    let g := fun T : Finset ℕ => ∏ i∈T,i
    let A := z.primesLE.powerset.filter fun T => g T ≤ Q
    have hp (T : Finset ℕ) (hT : T∈A) : ∀ i∈T, Nat.Prime i :=
      fun _ h => (Nat.mem_primesLE.mp (mem_powerset.mp (mem_filter.mp hT).1 h)).2
    have sub : A.image g ⊆ Icc 1 Q := by
      intro i hi
      obtain ⟨T,hT,rfl⟩ := mem_image.mp hi
      exact mem_Icc.mpr ⟨prod_pos (fun l hl => (hp T hT l hl).pos),(mem_filter.mp hT).2⟩
    have inj : Set.InjOn g A := by
      intro T hT V hV h
      exact (Nat.primeFactors_prod (hp T hT)).symm.trans
        ((congrArg Nat.primeFactors h).trans (Nat.primeFactors_prod (hp V hV)))
    have h := sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => he i)
    rw [sum_image inj] at h
    unfold A at h
    rw [sum_filter] at h
    exact h
  have h₂ : ∑ T∈z.primesLE.powerset, (16:ℝ)^T.card * f T ≤
      4*n*log n*(exp 544 * (log n)^32) := by
    have hl' : 0 ≤ log n := by linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (wedge hn hl hz) (by positivity))
    rw [mul_sum]
    apply sum_le_sum
    intro T hT
    let q := ∏ i∈T,i
    have hp : 0 < q := prod_pos fun i hi => (Nat.mem_primesLE.mp (mem_powerset.mp hT hi)).2.pos
    have hq' : f T ≤ 4*n*log n/q.totient := by
      change (if q ≤ Q then e q else 0) ≤ _
      split
      next h => exact dev_cap ha hx hp (h.trans hq) Y U _
      positivity
    exact (mul_le_mul_of_nonneg_left hq' (by positivity : 0≤(16:ℝ)^T.card)).trans_eq (by unfold q; ring)
  let L (T : Finset ℕ) := Real.sqrt (f T)
  let R (T : Finset ℕ) := (4:ℝ)^T.card * L T
  have l₀ (T : Finset ℕ) : L T ^ 2 = f T := Real.sq_sqrt (hE _)
  have l₁ (T : Finset ℕ) : L T * R T = (4:ℝ)^T.card * f T := by
    unfold R
    rw [mul_left_comm,←sq,l₀]
  have l₂ (T : Finset ℕ) : R T ^ 2 = (16:ℝ)^T.card * f T := by
    unfold R
    rw [mul_pow,pow_right_comm,l₀]
    norm_num
  have h := sum_mul_sq_le_sq_mul_sq z.primesLE.powerset L R
  simp_rw [l₁,l₂,l₀] at h
  simp only [remain,one_mul]
  exact h.trans (mul_le_mul h₁ h₂ (sum_nonneg fun _ _ => mul_nonneg (by positivity) (hE _))
    (sum_nonneg fun _ _ => he _))

lemma peak_bound {a : ℕ → ℝ} {X Y U : ℕ} (hy : Y ≤ X) (hu : 1 ≤ U) (q r : ℕ) :
    dev a X Y U q r ≤
      ‖(ap (fun i => a i) X U q r - ap (fun i => a i) Y U q r) -
      (q.totient:ℂ)⁻¹ * (actualMass (fun i => a i) X U - actualMass (fun i => a i) Y U)‖ := by
  apply le_trans _ (Complex.abs_re_le_norm _)
  rw [dev,decode a hy hu,decode a hy hu,mass_eq _ X U hu,mass_eq _ Y U hu]
  rw [← Complex.ofReal_natCast,← Complex.ofReal_inv,div_eq_inv_mul]
  simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,le_refl]

theorem weighted_bv :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, 2^k ≤ n → n < 2*2^k →
    ∀ Q : ℕ, 1 ≤ Q → (log n)^55*Q ≤ √((n/2:ℕ):ℝ) →
    ∀ a : ℕ → ℝ, (∀ i, a i ∈ Set.Icc (0:ℝ) 1) → (∀ i, a i ≠ 0 → Wide n i) →
    ∀ B : ℕ → Finset ℕ, ∀ z ≤ n,
      Ready (model a (top k n) (low k n) (cut k) Q B) ∧
      remain (model a (top k n) (low k n) (cut k) Q B) z.primesLE 1 * (log n)^6 ≤ n := by
  obtain ⟨C,hC,h⟩ := gn53_uniform 47
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [h,eventually_ge_atTop (2200:ℕ),hg.eventually_ge_atTop 1,
    hg.eventually_ge_atTop (4*C*exp 544)] with k hk hk' hl he n hn hu Q hq hQ a ha hm B z hz
  refine ⟨eligible ha _ _ _ _ B,?_⟩
  have hn' := (Nat.lt_two_pow_self (n:=k)).le.trans hn
  have hlog := log_le_log (by exact_mod_cast (show 0<k by omega)) (Nat.cast_le.mpr hn')
  have hl' : 1 ≤ log n := le_trans hl hlog
  have he' : 4*C*exp 544 ≤ log n := le_trans he hlog
  have hp : 0 < log n := by linarith
  have hqn : Q ≤ n := by
    have hd : (Q:ℝ) ≤ √(n:ℝ) := (le_mul_of_one_le_left (Nat.cast_nonneg Q)
      (one_le_pow₀ hl')).trans (hQ.trans (sqrt_le_sqrt (by exact_mod_cast Nat.div_le_self n 2)))
    exact_mod_cast hd.trans (sqrt_le_self_iff.mpr (.inr (by exact_mod_cast (show 1≤n by omega))))
  obtain ⟨h₀,_,hy,hx,_⟩ := scale hk' hn hu
  have hc := upper_rows (Y:=low k n) (U:=cut k) ha hx hqn B (by omega) hl' hz
  have hb := hk n hn hu Q hq hQ (fun i => a i) (fun i => by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (ha i).1]
    exact (ha i).2) (fun i hi => hm i (by simpa using hi))
    (peak a (top k n) (low k n) (cut k)) (fun q _ => (residue a _ _ _ q).choose_spec.1)
  have hb' := (sum_le_sum (s:=Icc 1 Q) (fun q _ =>
    peak_bound (a:=a) hy (by omega : 1 ≤ cut k) q (peak a _ _ _ q))).trans hb
  have hr := hc.trans (mul_le_mul_of_nonneg_right hb' (by positivity))
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (by positivity)
  rw [mul_pow]
  refine le_trans (mul_le_mul_of_nonneg_right hr (sq_nonneg _)) ?_
  have h₁ := he'.trans (show log n ≤ (log n)^2 by nlinarith)
  field_simp
  linarith [mul_le_mul_of_nonneg_left h₁ (sq_nonneg (n:ℝ))]

#print axioms upper_rows
#print axioms peak_bound
#print axioms weighted_bv
end GN53.ChenMean


