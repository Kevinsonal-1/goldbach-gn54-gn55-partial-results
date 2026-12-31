import WindowBV
import Switch
open AnalyticNumberTheory.PrimeDistribution Finset Real
open GN53.Packets.Chen
open scoped Classical
noncomputable section
namespace GN53.ChenMean
set_option maxHeartbeats 1800000

def tot (Q : ℕ) := ∑ q ∈ Icc 1 Q, (q.totient:ℝ)⁻¹
def miss (Q i : ℕ) := ∑ q ∈ Icc 1 Q with ¬i.Coprime q, (q.totient:ℝ)⁻¹

lemma paid {p z : ℕ} (hp : p.Prime) (hl : 0 < z) (hz : z < p) (Q : ℕ) :
    ∑ q ∈ Icc 1 Q with p ∣ q, (q.totient:ℝ)⁻¹ ≤ (z:ℝ)⁻¹ * tot Q := by
  have sub : (Icc 1 Q).filter (fun q => p ∣ q) ⊆ (Icc 1 Q).image (p*·) := by
    intro q hq
    obtain ⟨hi,hd⟩ := mem_filter.mp hq
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hi
    exact mem_image.mpr ⟨q/p,mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h₁ hd) hp.pos,
      (Nat.div_le_self _ _).trans h₂⟩,Nat.mul_div_cancel' hd⟩
  refine le_trans (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)) ?_
  rw [sum_image (fun i _ j _ he => Nat.eq_of_mul_eq_mul_left hp.pos he),tot,mul_sum]
  apply sum_le_sum
  intro m hm
  have hm' := Nat.totient_pos.mpr (mem_Icc.mp hm).1
  have ht := Nat.totient_super_multiplicative p m
  rw [Nat.totient_prime hp] at ht
  rw [←mul_inv]
  apply inv_anti₀ (by positivity)
  exact_mod_cast (Nat.mul_le_mul_right _ (by omega : z ≤ p-1)).trans ht

def Wide (n i : ℕ) : Prop :=
  ∃ r b : ℕ, r.Prime ∧ b.Prime ∧ n ≤ r^8 ∧ r ≤ b ∧ i=r*b

lemma widen {n i : ℕ} (h : Mark n i) : Wide n i := by
  obtain ⟨r,b,hr,hb,h₁,h₂,h₃,_,he⟩ := h
  exact ⟨r,b,hr,hb,h₁,le_of_not_gt fun g => h₂.not_ge
    (h₃.trans (Nat.pow_le_pow_left g.le 3)),he⟩

lemma mark_miss {n i z : ℕ} (hi : Wide n i) (hz : z^8 < n) (hz₀ : 0 < z) (Q : ℕ) :
    miss Q i ≤ 2*((z:ℝ)⁻¹ * tot Q) := by
  obtain ⟨r,b,hr,hb,hs,ht,rfl⟩ := hi
  have hr' : z < r := lt_of_not_ge fun h => hz.not_ge (hs.trans (Nat.pow_le_pow_left h 8))
  have hb' := hr'.trans_le ht
  let A := (Icc 1 Q).filter (fun q => r ∣ q)
  let B := (Icc 1 Q).filter (fun q => b ∣ q)
  have sub : (Icc 1 Q).filter (fun q => ¬(r*b).Coprime q) ⊆ A ∪ B := by
    intro q hq
    obtain ⟨hq,h⟩ := mem_filter.mp hq
    by_cases hd : r ∣ q
    · exact mem_union_left _ (mem_filter.mpr ⟨hq,hd⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hq,by
      by_contra hh
      exact h (Nat.Coprime.mul_left (hr.coprime_iff_not_dvd.mpr hd)
        (hb.coprime_iff_not_dvd.mpr hh))⟩)
  unfold miss
  refine le_trans (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)) ?_
  rw [two_mul]
  refine le_trans ?_ (add_le_add (paid hr hz₀ hr' Q) (paid hb hz₀ hb' Q))
  change _ ≤ (∑ q ∈ A, (q.totient:ℝ)⁻¹) + ∑ q ∈ B, (q.totient:ℝ)⁻¹
  rw [←sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => by positivity)

def line (a : ℕ → ℂ) (X U i : ℕ) :=
  a i * ((Chebyshev.psi (X/i:ℕ) : ℂ) - Chebyshev.psi U)
def actualMass (a : ℕ → ℂ) (X U : ℕ) := ∑ i ∈ Ioc U (X/U), line a X U i
def massNorm (a : ℕ → ℂ) (X U : ℕ) := ∑ i ∈ Ioc U (X/U), ‖line a X U i‖

lemma column {q X U i : ℕ} (hu : 1 ≤ U) (hi : i ∈ Ioc U (X/U)) :
    characterPolynomial ((Ioc U X).filter (· ≤ X/i)) col q 1 =
    psiChar (X/i:ℕ) (1 : DirichletCharacter ℂ q) - psiChar U (1 : DirichletCharacter ℂ q) := by
  have hi' := mem_Ioc.mp hi
  have hh : U ≤ X/i := (Nat.le_div_iff_mul_le (by omega : 0 < i)).mpr (by
    rw [mul_comm]; exact (Nat.le_div_iff_mul_le hu).mp hi'.2)
  unfold psiChar
  rw [Nat.floor_natCast,Nat.floor_natCast,←sum_sdiff_eq_sub (Icc_subset_Icc le_rfl hh)]
  have eq : (Ioc U X).filter (· ≤ X/i) = Icc 1 (X/i) \ Icc 1 U := by
    have := Nat.div_le_self X i
    ext j
    simp only [mem_filter,mem_Ioc,mem_sdiff,mem_Icc]
    omega
  unfold characterPolynomial
  rw [eq]
  exact sum_congr rfl fun _ _ => mul_comm _ _

lemma principal {Q X U q : ℕ} (hu : 1 ≤ U) (hx : U ≤ X) (hq : q ∈ Icc 1 Q)
    {a : ℕ → ℂ} (ha : ∀ i, ‖a i‖ ≤ 1) :
    ‖box a col X U q 1 - actualMass a X U‖ ≤
      ∑ i ∈ Ioc U (X/U), (2*charge Q X + if i.Coprime q then 0 else ‖line a X U i‖) := by
  obtain ⟨hq₁,hq₂⟩ := mem_Icc.mp hq
  have hQ : 1 ≤ Q := hq₁.trans hq₂
  have hc : 0 ≤ charge Q X := mul_nonneg (div_nonneg
    (log_nonneg (by exact_mod_cast Nat.mul_pos hQ hQ)) (log_pos one_lt_two).le)
    (log_nonneg (by exact_mod_cast hu.trans hx))
  have herr (y : ℕ) (hy : 1 ≤ y) (hy' : y ≤ X) :
      ‖psiChar y (1 : DirichletCharacter ℂ q) - Chebyshev.psi y‖ ≤ charge Q X := by
    rw [norm_sub_rev]
    refine (norm_psi_sub_psiChar_one_le (by exact_mod_cast hy) hq₁).trans ?_
    have hh := hq₂.trans (Nat.le_mul_of_pos_right Q hQ)
    exact mul_le_mul (div_le_div_of_nonneg_right (log_le_log
      (by exact_mod_cast (show 0 < q by omega)) (by exact_mod_cast hh)) (log_pos one_lt_two).le)
      (log_le_log (by exact_mod_cast (show 0 < y by omega)) (by exact_mod_cast hy'))
      (log_nonneg (by exact_mod_cast hy)) (div_nonneg
      (log_nonneg (by exact_mod_cast Nat.mul_pos hQ hQ)) (log_pos one_lt_two).le)
  unfold box cutoffCharacterBilinear actualMass
  rw [←sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro i hi
  split
  · rename_i hcop
    have h1 : (1 : DirichletCharacter ℂ q) i = 1 :=
      MulChar.one_apply ((ZMod.isUnit_iff_coprime i q).mpr hcop)
    have hix := mem_Ioc.mp hi
    have hy : U ≤ X/i := (Nat.le_div_iff_mul_le (by omega : 0 < i)).mpr (by
      rw [mul_comm]; exact (Nat.le_div_iff_mul_le hu).mp hix.2)
    rw [h1,mul_one,column hu hi,line,←mul_sub,sub_sub_sub_comm,norm_mul,add_zero,two_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (ha _)).trans ((norm_sub_le _ _).trans
      (add_le_add (herr _ (hu.trans hy) (Nat.div_le_self _ _)) (herr U hu hx)))
  · rename_i hcop
    have h0 : (1 : DirichletCharacter ℂ q) i = 0 := by
      simpa using (DirichletCharacter.apply_eq_zero_iff (1 : DirichletCharacter ℂ q) (i:ℤ)).mpr
        (fun h' => hcop (Nat.isCoprime_iff_coprime.mp h'))
    rw [h0,mul_zero,zero_mul,zero_sub,norm_neg]
    exact le_add_of_nonneg_left (by positivity)
def loss (a : ℕ → ℂ) (Q X U z : ℕ) :=
  2*charge Q X*((X/U:ℕ):ℝ)*tot Q + 2*((z:ℝ)⁻¹*tot Q)*massNorm a X U

theorem principal_sum {Q X U n z : ℕ} (hu : 1 ≤ U) (hx : U ≤ X)
    {a : ℕ → ℂ} (ha : ∀ i, ‖a i‖ ≤ 1) (hm : ∀ i, a i ≠ 0 → Wide n i)
    (hz : z^8 < n) (h₀ : 0 < z) :
    ∑ q ∈ Icc 1 Q, (q.totient:ℝ)⁻¹ * ‖box a col X U q 1 - actualMass a X U‖ ≤
      loss a Q X U z := by
  have hrow (q : ℕ) (hq : q ∈ Icc 1 Q) :
      (q.totient:ℝ)⁻¹ * ‖box a col X U q 1 - actualMass a X U‖ ≤
      2*charge Q X*((X/U:ℕ):ℝ)*(q.totient:ℝ)⁻¹ +
        ∑ i ∈ Ioc U (X/U), if ¬ i.Coprime q then (q.totient:ℝ)⁻¹ * ‖line a X U i‖ else 0 := by
    have hQ := (mem_Icc.mp hq).1.trans (mem_Icc.mp hq).2
    have hc : 0 ≤ charge Q X := mul_nonneg (div_nonneg
      (log_nonneg (by exact_mod_cast Nat.mul_pos hQ hQ)) (log_pos one_lt_two).le)
      (log_nonneg (by exact_mod_cast hu.trans hx))
    refine (mul_le_mul_of_nonneg_left (principal hu hx hq ha)
      (by positivity : 0 ≤ (q.totient:ℝ)⁻¹)).trans ?_
    rw [sum_add_distrib,mul_add,sum_const,nsmul_eq_mul,Nat.card_Ioc,
      mul_comm _ (2*charge Q X),mul_comm (2*charge Q X*((X/U:ℕ):ℝ)),mul_sum]
    refine add_le_add (by gcongr; exact Nat.sub_le _ _) ?_
    exact le_of_eq (sum_congr rfl fun i _ => by by_cases h : i.Coprime q <;> simp [h])
  refine (sum_le_sum hrow).trans ?_
  unfold loss
  rw [sum_add_distrib,←mul_sum,sum_comm]
  refine add_le_add le_rfl ?_
  rw [massNorm,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [←sum_filter,←sum_mul]
  by_cases he : a i = 0
  · simp [line,he]
  exact mul_le_mul_of_nonneg_right (mark_miss (hm i he) hz h₀ Q) (norm_nonneg _)

#print axioms widen
#print axioms mark_miss
#print axioms principal
#print axioms principal_sum
end GN53.ChenMean
