import Bilinear
-- Character grouping adapted from lixiang90/AnalyticNumberTheory-Lean
-- ShortIntervalsAndLinnik.lean, Apache 2.0, see LICENSE. Masks depend on q/d.
open AnalyticNumberTheory.PrimeDistribution Finset
open scoped Classical
noncomputable section
namespace GN53.ChenMean
set_option maxHeartbeats 1400000

def mask (m : ℕ) (w : ℕ → ℂ) (i : ℕ) := if i.Coprime m then w i else 0

theorem mask_char {q d : ℕ} (h : d ∣ q) (ψ : DirichletCharacter ℂ d)
    (w : ℕ → ℂ) (i : ℕ) :
    w i * DirichletCharacter.changeLevel h ψ i = mask (q/d) w i * ψ i := by
  have hh : i.Coprime q ↔ i.Coprime d ∧ i.Coprime (q/d) := by
    simpa only [Nat.mul_div_cancel' h] using (Nat.coprime_mul_iff_right (k:=i) (m:=d) (n:=q/d))
  have hz {j : ℕ} (χ : DirichletCharacter ℂ j) (hj : ¬i.Coprime j) : χ i = 0 := by
    simpa using (DirichletCharacter.apply_eq_zero_iff χ (i:ℤ)).mpr
      (fun h' => hj (Nat.isCoprime_iff_coprime.mp h'))
  unfold mask
  by_cases hq : i.Coprime q
  · rw [ite_eq_left (hh.mp hq).2]
    have he : DirichletCharacter.changeLevel h ψ i = ψ i := by
      simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ h
        (Nat.isCoprime_iff_coprime.mpr hq)
    rw [he]
  rw [hz _ hq,mul_zero]
  split
  · rename_i hm
    rw [hz _ (fun hd => hq (hh.mpr ⟨hd,hm⟩)),mul_zero]
  · simp

theorem mask_box {q d : ℕ} (h : d ∣ q) (ψ : DirichletCharacter ℂ d)
    (a b : ℕ → ℂ) (X U : ℕ) :
    box a b X U q (DirichletCharacter.changeLevel h ψ) =
    box (mask (q/d) a) (mask (q/d) b) X U d ψ := by
  unfold box cutoffCharacterBilinear characterPolynomial
  simp_rw [mask_char h ψ]

def family (a b : ℕ → ℂ) (X U m d : ℕ) :=
  ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter (·.IsPrimitive),
    ‖box (mask m a) (mask m b) X U d ψ‖

def other (a b : ℕ → ℂ) (X U q : ℕ) :=
  ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1, ‖box a b X U q χ‖

lemma induce (a b : ℕ → ℂ) (X U : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    other a b X U q = ∑ d ∈ q.divisors with 2 ≤ d, family a b X U (q/d) d := by
  unfold other family
  have : NeZero q := ⟨by omega⟩
  let S_d := q.divisors.filter (fun d => 2 ≤ d)
  have hfib :
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
          ‖box a b X U q χ‖ =
        ∑ d ∈ S_d,
          ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1).filter
            (fun χ => χ.conductor = d), ‖box a b X U q χ‖ := by
    refine (Finset.sum_fiberwise_of_maps_to ?_ _).symm
    intro χ hχ
    have hne1 : χ ≠ 1 := (Finset.mem_erase.mp hχ).1
    have hcond_ne1 : χ.conductor ≠ 1 := by
      intro h1
      exact hne1 (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h1)
    have hcond_pos : 0 < χ.conductor := Nat.pos_of_ne_zero (DirichletCharacter.conductor_ne_zero χ)
    simp only [S_d, Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨χ.conductor_dvd_level, (by omega : q ≠ 0)⟩, by omega⟩
  rw [hfib]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd_dvd : d ∣ q := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
  have hd2 : 2 ≤ d := (Finset.mem_filter.mp hd).2
  have : NeZero d := ⟨by omega⟩
  refine (Finset.sum_bij (fun ψ _ => DirichletCharacter.changeLevel hd_dvd ψ)
    ?_ ?_ ?_ ?_).symm
  · intro ψ hψ
    have hprim : ψ.IsPrimitive := (Finset.mem_filter.mp hψ).2
    have hcond : (DirichletCharacter.changeLevel hd_dvd ψ).conductor = d := by
      rw [DirichletCharacter.conductor_changeLevel ψ hd_dvd,
        (DirichletCharacter.isPrimitive_def ψ).mp hprim]
    have hne1 : DirichletCharacter.changeLevel hd_dvd ψ ≠ 1 := by
      intro h1
      have hc1 : (DirichletCharacter.changeLevel hd_dvd ψ).conductor = 1 := by
        rw [h1, DirichletCharacter.conductor_one]
      omega
    simp [Finset.mem_filter, Finset.mem_erase, hne1, hcond]
  · intro ψ₁ _ ψ₂ _ heq
    exact DirichletCharacter.changeLevel_injective hd_dvd heq
  · intro χ hχ
    have hcd : χ.conductor = d := (Finset.mem_filter.mp hχ).2
    refine ⟨DirichletCharacter.changeLevel (dvd_of_eq hcd) χ.primitiveCharacter, ?_, ?_⟩
    · have hprim : (DirichletCharacter.changeLevel (dvd_of_eq hcd) χ.primitiveCharacter).IsPrimitive := by
        rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_changeLevel,
          (DirichletCharacter.isPrimitive_def χ.primitiveCharacter).mp
            χ.primitiveCharacter_isPrimitive, hcd]
      simp [hprim]
    · rw [← DirichletCharacter.changeLevel_trans, DirichletCharacter.changeLevel_primitiveCharacter]
  · intro ψ _
    rw [mask_box]

theorem aggregate {a b : ℕ → ℂ} {X U Q : ℕ} {B : ℝ}
    (hb : ∀ m ∈ Icc 1 Q, ∑ d ∈ Icc 2 Q, (d.totient:ℝ)⁻¹ * family a b X U m d ≤ B) :
    ∑ q ∈ Icc 1 Q, (q.totient:ℝ)⁻¹ * other a b X U q ≤
    (∑ m ∈ Icc 1 Q, (m.totient:ℝ)⁻¹)*B := by
  let F := family a b X U
  have hf (m d : ℕ) : 0 ≤ F m d := sum_nonneg fun _ _ => norm_nonneg _
  let G := fun d m : ℕ => if 2 ≤ d then ((d*m).totient:ℝ)⁻¹ * F m d else 0
  have he : ∀ q ∈ Icc 1 Q, (q.totient:ℝ)⁻¹ * other a b X U q =
      ∑ d ∈ q.divisors, G d (q/d) := by
    intro q hq
    rw [induce a b X U (mem_Icc.mp hq).1,sum_filter,mul_sum]
    apply sum_congr rfl
    intro d hd
    simp only [G,Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1,F]
    split <;> simp
  rw [sum_congr rfl he,sum_Icc_divisors_swap Q G]
  have h₁ : ∀ d ∈ Icc 1 Q, (∑ m ∈ Icc 1 (Q/d), G d m) ≤
      ∑ m ∈ Icc 1 Q, if 2 ≤ d then (m.totient:ℝ)⁻¹*((d.totient:ℝ)⁻¹ * F m d) else 0 := by
    intro d hd
    have hd' := Nat.totient_pos.mpr (mem_Icc.mp hd).1
    refine le_trans (b:=∑ m ∈ Icc 1 Q, G d m)
      (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl (Nat.div_le_self _ _)) ?_) ?_
    · intro m _ _
      unfold G
      split
      · exact mul_nonneg (by positivity) (hf _ _)
      exact le_rfl
    apply sum_le_sum
    intro m hm
    have hm' := Nat.totient_pos.mpr (mem_Icc.mp hm).1
    unfold G
    split
    · rw [←mul_assoc,mul_comm ((m.totient:ℝ)⁻¹),←mul_inv]
      exact mul_le_mul_of_nonneg_right
        (inv_anti₀ (by exact_mod_cast Nat.mul_pos hd' hm')
          (by exact_mod_cast Nat.totient_super_multiplicative d m)) (hf m d)
    exact le_rfl
  refine (sum_le_sum h₁).trans ?_
  rw [sum_comm,sum_mul]
  apply sum_le_sum
  intro m hm
  have hfilter : (Icc 1 Q).filter (fun d => 2 ≤ d) = Icc 2 Q := by
    ext d
    simp only [mem_filter,mem_Icc]
    omega
  rw [←sum_filter,hfilter,←mul_sum]
  exact mul_le_mul_of_nonneg_left (hb m hm) (by positivity)

#print axioms mask_box
#print axioms induce
#print axioms aggregate
end GN53.ChenMean
