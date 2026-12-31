import Round5
namespace GN55
open Matrix Finset
noncomputable section
variable {ι : Type} [Fintype ι]

theorem vmv6 (u v x : ι → ℝ) : vecMulVec u v *ᵥ x = (v ⬝ᵥ x) • u := by
  ext i
  simp only [mulVec,dotProduct,vecMulVec_apply,Pi.smul_apply,smul_eq_mul,sum_mul]
  apply sum_congr rfl
  intro j _
  ring

theorem forced_first (M : Matrix ι ι ℝ) (a : ℝ) (ha : 0 < a) (P Q s t : ι → ℝ)
    (hl : M.rank + 2 ≤ Fintype.card ι)
    (he : ∀ x, M *ᵥ x = 0 → a • x + (s ⬝ᵥ x) • P + (t ⬝ᵥ x) • Q = 0) :
    s ⬝ᵥ P = -a ∧ t ⬝ᵥ P = 0 := by
  let f : (ι → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x => t ⬝ᵥ x
      map_add' := fun _ _ => dotProduct_add _ _ _
      map_smul' := fun _ _ => dotProduct_smul _ _ _ }
  obtain ⟨x,hx,hf,hne⟩ := pin M hl f
  change t ⬝ᵥ x = 0 at hf
  have hh := he x hx
  rw [hf,zero_smul,add_zero] at hh
  have hn : s ⬝ᵥ x ≠ 0 := by
    intro hz
    rw [hz,zero_smul,add_zero] at hh
    exact hne ((smul_eq_zero.mp hh).resolve_left ha.ne')
  have hi (v : ι → ℝ) : a*(v ⬝ᵥ x) + (s ⬝ᵥ x)*(v ⬝ᵥ P) = 0 := by
    have heq := congrArg (fun w => v ⬝ᵥ w) hh
    simpa only [dotProduct_add,dotProduct_smul,smul_eq_mul,dotProduct_zero] using heq
  constructor
  · apply mul_left_cancel₀ hn
    linear_combination hi s
  · have h := hi t
    rw [hf,mul_zero,zero_add] at h
    exact (mul_eq_zero.mp h).resolve_left hn

theorem forced_pair [DecidableEq ι] (M A U : Matrix ι ι ℝ) (a : ℝ)
    (ha : 0 < a) (u v s t : ι → ℝ)
    (hU : U*A = a • (1 : Matrix ι ι ℝ))
    (he : M = A + vecMulVec u s + vecMulVec v t)
    (hl : M.rank + 2 ≤ Fintype.card ι) :
    s ⬝ᵥ (U *ᵥ u) = -a ∧ t ⬝ᵥ (U *ᵥ u) = 0 ∧
    s ⬝ᵥ (U *ᵥ v) = 0 ∧ t ⬝ᵥ (U *ᵥ v) = -a := by
  have h (x : ι → ℝ) (hx : M *ᵥ x = 0) :
      a • x + (s ⬝ᵥ x) • (U *ᵥ u) + (t ⬝ᵥ x) • (U *ᵥ v) = 0 := by
    have hh : (U*M) *ᵥ x = 0 := by rw [← mulVec_mulVec,hx,mulVec_zero]
    rwa [he,Matrix.mul_add,Matrix.mul_add,hU,mul_vecMulVec,mul_vecMulVec,add_mulVec,
      add_mulVec,smul_mulVec,one_mulVec,vmv6,vmv6] at hh
  have h1 := forced_first M a ha (U *ᵥ u) (U *ᵥ v) s t hl h
  have h2 := forced_first M a ha (U *ᵥ v) (U *ᵥ u) t s hl
    (fun x hx => by rw [add_right_comm]; exact h x hx)
  exact ⟨h1.1,h1.2,h2.2,h2.1⟩
end
end GN55
#print axioms GN55.forced_pair
