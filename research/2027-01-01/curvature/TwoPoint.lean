import Mathlib
namespace CurvatureTwoPoint

/-- For u,v in a two-point gap after x,y and before z,w. -/
def roots (x y u v z w : ℤ) : ℤ × ℤ × ℤ × ℤ :=
  (x - 2*y + u, y - 2*u + v, u - 2*v + z, v - 2*z + w)

/-- Changes along (1,0), (0,1) and (2,1).  For the first internal
    root, each other factor stays fixed along at least one shift. -/
theorem shifts (x y u v z w t : ℤ) :
    let (a,b,c,d) := roots x y u v z w
    roots x y (u+t) v z w = (a+t,b-2*t,c+t,d) ∧
    roots x y u (v+t) z w = (a,b+t,c-2*t,d+t) ∧
    roots x y (u+2*t) (v+t) z w = (a+2*t,b-3*t,c,d+t) ∧
    roots x y (u+t) (v+2*t) z w = (a+t,b,c-3*t,d+2*t) := by
  simp only [roots, Prod.mk.injEq]
  repeat' first | constructor | ring

theorem determinant (x y u v z w : ℤ) :
    let (_,b,c,_) := roots x y u v z w
    2*(y-b)+(z-c) = 3*u ∧ (y-b)+2*(z-c) = 3*v := by
  simp only [roots]
  constructor <;> ring

/-- Once u is fixed, there are at most four extra forbidden residues
    among six or more candidates for v. -/
theorem surviving {α : Type*} [DecidableEq α] (S : Finset α)
    (h : 6 ≤ S.card) (a b c d : α) :
    2 ≤ (S \ {a,b,c,d}).card := by
  have hc : ({a,b,c,d} : Finset α).card ≤ 4 := by
    have h1 := Finset.card_insert_le a ({b,c,d} : Finset α)
    have h2 := Finset.card_insert_le b ({c,d} : Finset α)
    have h3 := Finset.card_insert_le c ({d} : Finset α)
    rw [Finset.card_singleton] at h3
    omega
  have hs := Finset.le_card_sdiff ({a,b,c,d} : Finset α) S
  omega

/-- A single remaining variable forces an affine relation between the
    three roots, even when both pairs of endpoints are fixed. -/
theorem oneGap (x y u z w : ℤ) :
    (x-2*y+u) - (u-2*z+w) = x-w+2*(z-y) ∧
    2*(x-2*y+u)+(y-2*u+z) = 2*x-3*y+z := by
  constructor <;> ring
#print axioms shifts
#print axioms determinant
#print axioms surviving
#print axioms oneGap
end CurvatureTwoPoint
