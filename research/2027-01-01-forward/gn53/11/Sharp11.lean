import Dual11
namespace GN53.Net
noncomputable section
set_option maxHeartbeats 1800000

lemma tight {i : ℕ} (hl : 100 ≤ i) (hu : i ≤ 300) :
    U i + i*1000000 ≤ 362400000 := by
  induction i,hl using Nat.le_induction with
  | base => exact Nat.add_le_add_right (by decide +kernel : U 100 ≤ 262400000) _
  | succ i hi ih =>
    obtain ⟨hm,_,_,_,h,_⟩ := of_decide_eq_true (slopes hi (by omega))
    rw [ite_eq_left (by omega : i<300)] at h
    have := ih (by omega)
    omega

lemma small_bound {x : ℝ} (hx : 1 ≤ x) (hu : x ≤ 3) :
    1+fee U x ≤ 3624/1000/x := by
  have hi := idx (by linarith : 0≤x)
  have h₀ := (middle hx (by linarith)).1
  have h₁ : cell x ≤ 300 := by exact_mod_cast (show (cell x:ℝ) ≤ 300 by linarith)
  have hs : val U x + M*x ≤ 362400000 := by
    by_cases he : cell x = 300
    · have ht := (sides U (by linarith : 0≤x) (next_cell hx (by linarith)).1).2
      have hh : (U (cell x):ℝ)+(cell x:ℝ)*1000000 ≤ 362400000 := by
        exact_mod_cast tight h₀ h₁
      rw [he] at hh ht
      norm_num at hh
      unfold M
      linarith
    have h₂ : (U (cell x):ℝ)+(cell x:ℝ)*1000000 ≤ 362400000 := by
      exact_mod_cast tight h₀ h₁
    have h₃ : (U (cell x+1):ℝ)+((cell x:ℝ)+1)*1000000 ≤ 362400000 := by
      exact_mod_cast tight (i:=cell x+1) (by omega) (by omega)
    unfold val line M
    linarith only [mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hi.2.le),
      mul_le_mul_of_nonneg_left h₃ (sub_nonneg.mpr hi.1)]
  have hp : 0 < x := by linarith
  unfold fee M
  unfold M at hs
  field_simp
  linarith


#print axioms small_bound
end
end GN53.Net

namespace Barycenter.BV.Dynamic
open Finset Real Sifting GN53.Net
noncomputable section
set_option maxHeartbeats 1600000
theorem shallow_main {X : Data} {w : ℕ}
    (h : Ready X) (hdX : 0<X.D) (hw : 10000 ≤ w) (hf : From w) (hL : 1000 ≤ log w)
    (S : Finset ℕ) (z d r : ℕ) (s : ℝ) (hz : w≤z) (ok : sharp X S) (hi : ∀ i∈S,i≤z)
    (hd : 0<d) (hr : r.Coprime d) (co : ∀ i∈S,d.Coprime i)
    (hs : 1≤ s) (hsu : s≤3) (hv : log d + log ((w^w:ℕ):ℝ) + (s+1/20)*scale S z ≤ log X.D) :
    actual X S d r ≤ base X S d*(3624/1000/s)+remain X S d := by
  have hh := (dual h hdX hw hf hL S z d r s hz ok hi hd hr co hs (by linarith) hv).1
  unfold dif at hh
  linarith only [hh,mul_le_mul_of_nonneg_left (small_bound hs hsu) (positive X h ok.1 d)]

theorem full_main {X : Data} {w : ℕ}
    (h : Ready X) (hdX : 0<X.D) (hw : 10000 ≤ w) (hf : From w) (hL : 1000 ≤ log w)
    (S : Finset ℕ) (z d r : ℕ) (hz : w≤z) (ok : sharp X S) (hi : ∀ i∈S,i≤z)
    (hd : 0<d) (hr : r.Coprime d) (co : ∀ i∈S,d.Coprime i)
    (hv : log d + log ((w^w:ℕ):ℝ) + (399/100)*scale S z ≤ log X.D) :
    97/100*base X S d ≤ actual X S d r+remain X S d := by
  have hh := (dual h hdX hw hf hL S z d r (394/100) hz ok hi hd hr co
    (by norm_num) (by norm_num) (by linarith)).2
  unfold dif at hh
  linarith only [hh,mul_le_mul_of_nonneg_left GN53.Net.lower (positive X h ok.1 d)]

#print axioms shallow_main
#print axioms full_main
end
end Barycenter.BV.Dynamic
