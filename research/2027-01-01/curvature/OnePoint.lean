import Mathlib
namespace CurvatureInterface
/-- The four boundary offsets, followed by two independent central choices. -/
def row (i : Fin 7) (j : Fin 6) : ℤ :=
  (![![1,-2,0,0,1,0], ![0,1,1,0,-2,0], ![0,0,-2,1,1,0],
      ![1,-2,0,0,0,1], ![0,1,1,0,0,-2], ![0,0,-2,1,0,1],
      ![0,0,0,0,1,-1]] : Fin 7 → Fin 6 → ℤ) i j

def minor (i j : Fin 7) (r s : Fin 6) : ℤ :=
  row i r * row j s - row i s * row j r

set_option maxRecDepth 6000 in
theorem nonparallel : ∀ i j : Fin 7, i ≠ j →
    ∃ r s : Fin 6, minor i j r s ≠ 0 ∧ |minor i j r s| ≤ 4 := by
  decide +kernel

theorem survives {p : ℤ} (hp : 4 < p) {i j : Fin 7} (h : i ≠ j) :
    ∃ r s : Fin 6, ¬ p ∣ minor i j r s := by
  obtain ⟨r,s,h0,hs⟩ := nonparallel i j h
  refine ⟨r,s,fun hd => ?_⟩
  have hpos : 0 < |minor i j r s| := abs_pos.mpr h0
  have hd' : p ∣ |minor i j r s| := by
    rcases le_total 0 (minor i j r s) with hl|hl
    · rwa [abs_of_nonneg hl]
    · rwa [abs_of_nonpos hl, dvd_neg]
  have hh := Int.le_of_dvd hpos hd'
  omega

/-- The product correlation of two translated weights depends on
    their offset difference, in any finite additive abelian group. -/
theorem translate {G : Type*} [AddCommGroup G] [Fintype G]
    (V : G → ℝ) (u v : G) :
    (∑ x : G, V (x+u) * V (x+v)) =
      ∑ x : G, V (x+(u-v)) * V x := by
  apply Fintype.sum_equiv (Equiv.addRight v)
  intro x
  change V (x+u) * V (x+v) = V (x+v+(u-v)) * V (x+v)
  rw [show x+v+(u-v) = x+u by abel]

#print axioms survives
#print axioms translate
end CurvatureInterface
