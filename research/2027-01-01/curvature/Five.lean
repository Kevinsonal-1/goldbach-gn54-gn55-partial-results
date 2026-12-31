import Mathlib
namespace CurvatureFive
variable {p : ℕ} [Fact p.Prime]

lemma small (hp : 7 ≤ p) {t : ℕ} (ht : 0 < t) (hu : t ≤ 5) :
    (t : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun hd => (by omega : ¬p ≤ t) (Nat.le_of_dvd ht hd)

lemma choose (hp : 7 ≤ p) (b : ZMod p) :
    ∃ t : ZMod p, t ≠ 0 ∧ t^2 ≠ b ∧ t^2 ≠ -b := by
  have h2 : (2 : ZMod p) ≠ 0 := by simpa using small hp (t:=2) (by decide) (by decide)
  have h3 : (3 : ZMod p) ≠ 0 := by simpa using small hp (t:=3) (by decide) (by decide)
  have h5 : (5 : ZMod p) ≠ 0 := by simpa using small hp (t:=5) (by decide) (by decide)
  have ha : (2 : ZMod p)^2 ≠ 1 := fun he => h3 (by linear_combination he)
  have hb : (2 : ZMod p)^2 ≠ -1 := fun he => h5 (by linear_combination he)
  by_cases h : 1 = b ∨ 1 = -b
  · refine ⟨2,h2,?_⟩
    rcases h with h|h
    · rw [← h]; exact ⟨ha,hb⟩
    · have : b = -1 := by rw [h, neg_neg]
      rw [this, neg_neg]
      exact ⟨hb,ha⟩
  · exact ⟨1,one_ne_zero,by simpa using h⟩

theorem difference (hp : 7 ≤ p) (a : ZMod p) :
    ∃ s t : ZMod p, ¬ IsSquare s ∧ ¬ IsSquare t ∧ t-s=a := by
  obtain ⟨u,hu⟩ := FiniteField.exists_nonsquare (F := ZMod p)
    (by rw [ZMod.ringChar_zmod_n]; omega)
  have hn : u ≠ 0 := fun h => hu (by rw [h]; exact IsSquare.zero)
  have h2 : (2 : ZMod p) ≠ 0 := by simpa using small hp (t:=2) (by decide) (by decide)
  obtain ⟨z,hz,hs,ht⟩ := choose hp (a/u)
  let r := (z-a/u/z)/2
  let w := (z+a/u/z)/2
  have hr : r ≠ 0 := by
    apply div_ne_zero _ h2
    exact sub_ne_zero.mpr fun e => hs (by rw [sq, (eq_div_iff hz).mp e])
  have hw : w ≠ 0 := by
    apply div_ne_zero _ h2
    intro e
    have he : z = -(a/u)/z := by rw [neg_div]; exact eq_neg_of_add_eq_zero_left e
    exact ht (by rw [sq, (eq_div_iff hz).mp he])
  have hns (v : ZMod p) (hv : v ≠ 0) : ¬ IsSquare (u*v^2) := by
    rintro ⟨y,hy⟩
    exact hu ⟨y/v, by rw [div_mul_div_comm, ← hy, ← sq, mul_div_cancel_right₀ _ (pow_ne_zero _ hv)]⟩
  refine ⟨u*r^2,u*w^2,hns r hr,hns w hw,?_⟩
  dsimp [r,w]
  field_simp
  ring

theorem admissible (hp : 7 ≤ p) (n : ZMod p) :
    ∃ x v : ZMod p, ∀ i : ZMod p,
      x+i*v+15*i*(i-1) ≠ 0 ∧ n-(x+i*v+15*i*(i-1)) ≠ 0 := by
  have h3 : (3 : ZMod p) ≠ 0 := by simpa using small hp (t:=3) (by decide) (by decide)
  have h5 : (5 : ZMod p) ≠ 0 := by simpa using small hp (t:=5) (by decide) (by decide)
  have hf : (15 : ZMod p) ≠ 0 := by
    rw [show (15 : ZMod p) = 3*5 by ring]
    exact mul_ne_zero h3 h5
  obtain ⟨s,t,hs,ht,hst⟩ := difference hp (n/15)
  have he := (eq_div_iff hf).mp hst
  refine ⟨-15*s,15, fun i => ?_⟩
  rw [show -15*s+i*15+15*i*(i-1) = 15*(i*i-s) by ring,
      show n-15*(i*i-s)=15*(t-i*i) by linear_combination -he]
  exact ⟨mul_ne_zero hf (sub_ne_zero.mpr fun h => hs ⟨i,h.symm⟩),
    mul_ne_zero hf (sub_ne_zero.mpr fun h => ht ⟨i,h⟩)⟩
#print axioms difference
#print axioms admissible
end CurvatureFive
