import ForcedPair
namespace GN55
open Matrix Finset
noncomputable section
variable {d : ℕ}

def missing6 (T : Table) (r : Fin d) (J : Finset ℕ) : Table :=
  fun i j t => if i=r.val ∧ j ∈ J ∧ t=0 then 0 else T i j t

def stripe6 (T : Table) (r : Fin d) (J : Finset ℕ) (j : Fin d) :=
  if j.val ∈ J then T r j 0 else 0

def part6 (b : Fin 3) (w : Fin d → ℝ) : Ix d → ℝ :=
  fun z => if z.1=b then w z.2 else 0

def unit6 (b : Fin 3) (r : Fin d) : Ix d → ℝ := Pi.single (b,r) 1

theorem part6_dot (b : Fin 3) (w : Fin d → ℝ) (v : Ix d → ℝ) :
    part6 b w ⬝ᵥ v = ∑ j, w j * v (b,j) := by
  rw [dotProduct,Fintype.sum_prod_type,sum_comm]
  simp [part6,ite_mul]

theorem split6 (T : Table) (r : Fin d) (J : Finset ℕ) :
    block d T = block d (missing6 T r J) +
      vecMulVec (unit6 1 r) (part6 2 (stripe6 T r J)) +
      vecMulVec (unit6 2 r) (-part6 1 (stripe6 T r J)) := by
  ext ⟨a,i⟩ ⟨b,j⟩
  have hiff : i.val = r.val ↔ i=r := Fin.val_inj
  fin_cases a <;> fin_cases b <;>
    simp [block,skew,missing6,unit6,vecMulVec_apply,Pi.single_apply,part6,stripe6,hiff] <;>
    split_ifs <;> simp_all

def testWeight6 (U : Matrix (Ix d) (Ix d) ℝ) (r j : Fin d) (b c e f : ℝ) :=
  b*U (2,j) (1,r) - c*U (1,j) (1,r) + e*U (2,j) (2,r) - f*U (1,j) (2,r)

theorem stripe_obstruction {T : Table} {r : Fin d} {J : Finset ℕ}
    (U : Matrix (Ix d) (Ix d) ℝ) {a : ℝ} (ha : 0 < a)
    (hu : U * block d (missing6 T r J) = a • (1 : Matrix (Ix d) (Ix d) ℝ))
    (hl : (block d T).rank + 2 ≤ 3*d) (b c e f : ℝ) :
    (∑ j, stripe6 T r J j * testWeight6 U r j b c e f) = -a*(b+f) := by
  have hh := forced_pair _ _ U a ha _ _ _ _ hu (split6 T r J) (by simpa [Ix] using hl)
  simp only [unit6,mulVec_single_one,neg_dotProduct,part6_dot,Matrix.col,Matrix.transpose_apply] at hh
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hh
  have hs (j : Fin d) : stripe6 T r J j * testWeight6 U r j b c e f =
      b*(stripe6 T r J j*U (2,j) (1,r)) - c*(stripe6 T r J j*U (1,j) (1,r)) +
      e*(stripe6 T r J j*U (2,j) (2,r)) - f*(stripe6 T r J j*U (1,j) (2,r)) := by
    unfold testWeight6
    ring
  simp only [hs,sum_add_distrib,sum_sub_distrib,← mul_sum]
  linear_combination b*h₁ + c*h₂ + e*h₃ + f*h₄

theorem robust6 {T : Table} {r : Fin d} {J : Finset ℕ} (hd : Even d)
    (U : Matrix (Ix d) (Ix d) ℝ) {a : ℝ} (ha : 0 < a)
    (hu : U * block d (missing6 T r J) = a • (1 : Matrix (Ix d) (Ix d) ℝ))
    (b c e f : ℝ) (hb : 0 < b+f)
    (ht : ∀ j : Fin d, j.val ∈ J → 0 ≤ T r j 0)
    (hw : ∀ j : Fin d, j.val ∈ J → 0 ≤ testWeight6 U r j b c e f) :
    Large d T := by
  have hh : 3*d ≤ (block d T).rank+1 := by
    by_contra! hl
    have hs := stripe_obstruction U ha hu (by omega) b c e f
    have hn : 0 ≤ ∑ j, stripe6 T r J j * testWeight6 U r j b c e f := by
      apply sum_nonneg
      intro j _
      unfold stripe6
      split_ifs with hj
      · exact mul_nonneg (ht j hj) (hw j hj)
      · rw [zero_mul]
    rw [hs,neg_mul] at hn
    exact (neg_neg_of_pos (mul_pos ha hb)).not_ge hn
  exact fun _ _ _ _ hr => enough hr hd hh

theorem robust_actual {n : ℕ} (hn : 65536 ≤ n) {r : Fin (size n)} {J : Finset ℕ}
    (U : Matrix (Ix (size n)) (Ix (size n)) ℝ) {a : ℝ} (ha : 0 < a)
    (hu : U * block (size n) (missing6 (freq n) r J) = a • 1)
    (b c e f : ℝ) (hb : 0 < b+f)
    (hw : ∀ j : Fin (size n), j.val ∈ J → 0 ≤ testWeight6 U r j b c e f) :
    Large (size n) (freq n) := by
  apply robust6 (size_even hn) U ha hu b c e f hb _ hw
  intro j _
  unfold freq
  positivity
end
end GN55
#print axioms GN55.stripe_obstruction
#print axioms GN55.robust6
#print axioms GN55.robust_actual

