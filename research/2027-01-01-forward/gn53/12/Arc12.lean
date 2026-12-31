import Core9
namespace GN53.Arc
open Finset
open scoped Classical
set_option maxHeartbeats 2000000

def Good (k n H h x : ℕ) : Prop :=
    8*k*H ≤ h*x%n ∧ h*x%n < 8*k*H+H

def part (k h q : ℕ) := k*q/h

lemma small {d : ℕ} {c : ℕ → ℤ} (hc : ∀ i<d, |c i|≤2)
    {a : ℕ → ℕ} {u L W : ℕ} (h : ∀ i<d,L≤u*a i ∧ u*a i<L+W) :
    |(u:ℤ)*(∑ i∈range d,c i*a i) - L*(∑ i∈range d,c i)| ≤ 2*(d:ℤ)*W := by
  rw [mul_sum,mul_sum,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g:=fun _ => 2*(W:ℤ)) ?_).trans
    (by simp;exact le_of_eq (by ring)))
  intro i hi
  have h₁ := h i (mem_range.mp hi)
  rw [show (u:ℤ)*(c i*a i)-L*c i=c i*(u*a i-L) by ring,abs_mul]
  apply mul_le_mul (hc i (mem_range.mp hi)) _ (abs_nonneg _) (by decide)
  rw [abs_le]
  exact_mod_cast (by omega : -((W:ℤ)) ≤ ((u*a i:ℕ):ℤ)-L ∧ ((u*a i:ℕ):ℤ)-L ≤ W)

lemma vanish {v D E : ℤ} (hp : 0<D) (h : |E|<D) (he : D*v=E) : v=0 := by
  by_contra hv
  rw [←he,abs_mul,abs_of_pos hp] at h
  exact h.not_ge (le_mul_of_one_le_right hp.le (by rw [abs_eq_max_neg];omega))

lemma isolate {k H h n C V R E : ℤ}
    (hk : 20≤k) (hH : 0<H) (hn : 16*k^2*H≤n) (hh : H≤h ∧ h≤3*H)
    (hc : |C|≤k) (hr : |R-8*k*H*C|≤k*H)
    (he : |E|<k) (eq : h*E=n*V+R) : V=0 ∧ C=0 := by
  have e := mul_le_mul hh.2 he.le (abs_nonneg _) (by omega)
  rw [← abs_of_pos (by omega : 0<h)] at e
  rw [← abs_mul,eq,abs_le] at e
  have c := mul_le_mul_of_nonneg_left hc (show 0≤8*k*H by positivity)
  rw [←abs_of_pos (by positivity : 0<8*k*H)] at c
  rw [←abs_mul,abs_of_pos (by positivity : 0<8*k*H),abs_le] at c
  rw [abs_le] at hr
  have h₀ : k*H≤k^2*H := by nlinarith [mul_nonneg (show 0≤k^2-k by nlinarith) hH.le]
  have hp : 0<k*H := by positivity
  have hv : V=0 := vanish (E:=n*V) (by linarith : 0<n)
    (by rw [abs_lt];constructor <;> linarith) rfl
  refine ⟨hv,vanish (E:=8*k*H*C) (by positivity : 0<8*k*H) ?_ rfl⟩
  rw [hv,mul_zero] at e
  rw [abs_lt];constructor <;> linarith

#print axioms small
#print axioms vanish
#print axioms isolate
end GN53.Arc
