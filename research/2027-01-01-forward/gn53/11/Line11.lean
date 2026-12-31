import Net11
namespace GN53.Net
noncomputable section
set_option maxHeartbeats 1000000
abbrev M : ℝ := 100000000
def cell (x : ℝ) := ⌊100*x⌋₊
def line (A : ℕ → ℕ) (i : ℕ) (x : ℝ) :=
  (i+1-100*x)*(A i:ℝ)+(100*x-i)*(A (i+1):ℝ)
def val (A : ℕ → ℕ) (x : ℝ) := line A (cell x) x
def fee (A : ℕ → ℕ) (x : ℝ) := val A x/(M*x)

lemma idx {x : ℝ} (hx : 0 ≤ x) :
    (cell x : ℝ) ≤ 100*x ∧ 100*x < (cell x:ℝ)+1 :=
  ⟨Nat.floor_le (by positivity),Nat.lt_floor_add_one _⟩

lemma middle {x : ℝ} (hx : 1 ≤ x) (hu : x < 15) :
    100 ≤ cell x ∧ cell x < 1500 := by
  obtain ⟨h₀,h₁⟩ := idx (by linarith : 0≤x)
  have h₂ : (99:ℝ)<cell x ∧ (cell x:ℝ)<1500 := by constructor <;> linarith
  have h₃ : 99 < cell x ∧ cell x < 1500 := by exact_mod_cast h₂
  omega

lemma sides (A : ℕ → ℕ) {x : ℝ} (hx : 0 ≤ x)
    (h : A (cell x+1) ≤ A (cell x)) :
    (A (cell x+1):ℝ) ≤ val A x ∧ val A x ≤ (A (cell x):ℝ) := by
  obtain ⟨h₀,h₁⟩ := idx hx
  have hd : (A (cell x+1):ℝ) ≤ A (cell x) := by exact_mod_cast h
  unfold val line
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr h₁.le)]
  linarith only [mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr h₀)]

lemma fee_pos (A : ℕ → ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ fee A x := by
  obtain ⟨h₀,h₁⟩ := idx hx
  have := sub_nonneg.mpr h₀
  have := sub_nonneg.mpr h₁.le
  unfold fee val line M
  positivity

lemma slide (A : ℕ → ℕ) {i : ℕ} {x y c : ℝ} (hxy : x ≤ y)
    (h : c ≤ 100*((A i:ℝ)-A (i+1))) :
    line A i y + (y-x)*c ≤ line A i x := by
  unfold line
  linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hxy)]

lemma drop (A : ℕ → ℕ) {x y c : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hu : y ≤ x+1/100)
    (h : c ≤ 100*((A (cell x):ℝ)-A (cell x+1)))
    (h' : c ≤ 100*((A (cell x+1):ℝ)-A (cell x+2))) :
    val A y + (y-x)*c ≤ val A x := by
  have hi := idx hx
  have hj := idx (hx.trans hxy)
  have h₀ : (cell x:ℝ) < (cell y:ℝ)+1 ∧ (cell y:ℝ)<(cell x:ℝ)+2 := by constructor <;> linarith
  have h₁ : cell x < cell y+1 ∧ cell y < cell x+2 := by exact_mod_cast h₀
  unfold val
  by_cases he : cell y = cell x
  · rw [he]; exact slide A hxy h
  rw [show cell y=cell x+1 by omega]
  let z := ((cell x:ℝ)+1)/100
  have hxz : x ≤ z := by unfold z;linarith
  have hzy : z ≤ y := by
    rw [show cell y=cell x+1 by omega,Nat.cast_add,Nat.cast_one] at hj
    unfold z;linarith
  have hm : line A (cell x) z = line A (cell x+1) z := by
    unfold line z
    push_cast
    ring
  linarith only [slide A hxz h,slide A hzy h',hm]

lemma child {x : ℝ} (hx : 2 ≤ x) : cell (x-1) = cell x - 100 := by
  have i := idx (by linarith : 0 ≤ x)
  have j := idx (by linarith : 0 ≤ x-1)
  have h : (cell x:ℝ)<(cell (x-1):ℝ)+101 ∧ (cell (x-1):ℝ)+99<(cell x:ℝ) := by
    constructor <;> linarith
  have h' : cell x < cell (x-1)+101 ∧ cell (x-1)+99 < cell x := by exact_mod_cast h
  omega

lemma slope (A B : ℕ → ℕ) {x : ℝ} (hx : 2 ≤ x) (hB : B (cell (x-1)+1) ≤ B (cell (x-1)))
    {i : ℕ} (h : B (cell x-100) ≤ (cell x-100)*(A i-A (i+1))) (hm : A (i+1) ≤ A i) :
    M*fee B (x-1) ≤ 100*((A i:ℝ)-A (i+1)) := by
  have ht := idx (by linarith : 0≤x-1)
  rw [←child hx] at h
  have h' : (B (cell (x-1)):ℝ) ≤ (cell (x-1):ℝ)*((A i:ℝ)-A (i+1)) := by
    rw [← Nat.cast_sub hm]
    exact_mod_cast h
  have h₀ : (A (i+1):ℝ) ≤ A i := by exact_mod_cast hm
  have hh := ((sides B (by linarith : 0≤x-1) hB).2.trans h').trans
    (mul_le_mul_of_nonneg_right ht.1 (sub_nonneg.mpr h₀))
  unfold fee
  rw [←mul_div_assoc,div_le_iff₀ (by unfold M; have : 0<x-1 := (by linarith); positivity)]
  unfold M
  linarith only [hh]

#print axioms drop
#print axioms slope
end
end GN53.Net
