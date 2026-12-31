import Packing
namespace GN53.Slots.Variance
open Finset
set_option maxHeartbeats 1000000
abbrev W (d : ℕ) := Fin d → Fin 3
def signed {d : ℕ} (x : ℕ → ℤ) (f : W d) : ℤ :=
  ∑ i ∈ range d, digit (word f i) * x i

lemma signed_snoc {d : ℕ} (x : ℕ → ℤ) (a : Fin 3) (f : W d) :
    signed x ((Fin.snocEquiv (fun _ : Fin (d+1) => Fin 3)) (a,f)) =
      signed x f + digit a * x d := by
  unfold signed
  rw [sum_range_succ, Fin.snocEquiv_apply]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    have h := mem_range.mp hi
    have h' : i < d+1 := by omega
    have he : (⟨i,h'⟩ : Fin (d+1)) = (⟨i,h⟩ : Fin d).castSucc := rfl
    simp only [word,dite_eq_left h,dite_eq_left h',he,Fin.snoc_castSucc]
  · simp only [word,dite_eq_left (show d < d+1 by omega)]
    rw [show (⟨d,by omega⟩ : Fin (d+1)) = Fin.last d by rfl,Fin.snoc_last]

theorem second_moment (d : ℕ) (x : ℕ → ℤ) :
    3*(∑ f : W d, (signed x f)^2) = 2*3^d*(∑ i ∈ range d, x i ^ 2) := by
  induction d with
  | zero => simp [signed]
  | succ d ih =>
    rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (d+1) => Fin 3)),
      Fintype.sum_prod_type, sum_comm]
    have aux (f : W d) :
        (∑ a : Fin 3, (signed x ((Fin.snocEquiv (fun _ : Fin (d+1) => Fin 3)) (a,f)))^2) =
        3*(signed x f)^2 + 2*x d^2 := by
      simp only [signed_snoc,Fin.sum_univ_three]
      norm_num [digit]
      ring
    simp_rw [aux]
    rw [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,sum_range_succ]
    simp only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
    rw [ih,pow_succ]
    ring

lemma shift_squares (m : ℕ) (y : ℤ) :
    3*(∑ i ∈ range m, (y+2*i+1-m)^2) = (m:ℤ)*(3*y^2+m^2-1) := by
  induction m generalizing y with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,mul_add]
    push_cast
    have he (i : ℕ) : y+2*(i:ℤ)+1-((m:ℤ)+1) = y-1+2*i+1-m := by ring
    simp_rw [he]
    rw [ih]
    ring

#print axioms second_moment
#print axioms shift_squares
end GN53.Slots.Variance

