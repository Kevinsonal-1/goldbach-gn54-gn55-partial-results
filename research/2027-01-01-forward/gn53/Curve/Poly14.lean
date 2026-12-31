import Pressure13
namespace GN53.Narrow
open Real Finset Filter GN53.Packets GN53.Packets.Chen GN53.Packets.Slice GN53.Packets.Slice.Front GN53.ChenGrid
open Barycenter.BV
open Barycenter.BV.Dynamic.Cut (depth)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
variable {k n z a b i : ℕ}

def poly (i : ℕ) : ℝ :=
  let y := ((i:ℝ)+1-4608)/3072
  1/(2448/1000)+y/(2448/1000)^2+y^2/((2448/1000)^2*(1948/1000))

lemma quad (hi : i<6144) {s : ℝ}
    (h : 3948/1000-((i:ℝ)+1)/3072 ≤ s) : 1/s ≤ poly i ∧ 0<s := by
  have hu : (i:ℝ)+1≤6144 := by exact_mod_cast (by omega : i+1≤6144)
  have hd : 1948/1000 ≤ 3948/1000-((i:ℝ)+1)/3072 := by linarith
  refine ⟨(one_div_le_one_div_of_le (by linarith) h).trans ?_,by linarith⟩
  rw [div_le_iff₀ (by linarith)]
  unfold poly
  dsimp
  rw [←sub_nonneg]
  convert div_nonneg (mul_nonneg (sq_nonneg (((i:ℝ)+1-4608)/3072))
    (sub_nonneg.mpr hd)) (by norm_num : (0:ℝ)≤(2448/1000)^2*(1948/1000)) using 1
  ring

def coef : ℝ := 10001/10000*(100001/100000)*(3624/1000)*(2501/2500)/24576

def anti (i : ℕ) : ℝ :=
  let x := (i:ℝ)-4608
  x/(2448/1000)+x*(x+1)/(2*3072*(2448/1000)^2)
    + x*(x+1)*(2*x+1)/(6*3072^2*(2448/1000)^2*(1948/1000))

lemma debit : ∑ i ∈ Ico 3072 6144,coef*poly i ≤ 189/1000 := by
  have h (i : ℕ) : poly i=anti (i+1)-anti i := by
    unfold poly anti
    dsimp
    push_cast
    ring
  rw [←mul_sum]
  simp_rw [h]
  have ht (j : ℕ) (hj : 3072≤j) :
      ∑ i ∈ Ico 3072 j,(anti (i+1)-anti i) = anti j - anti 3072 := by
    induction j,hj using Nat.le_induction with
    | base => simp
    | succ j hj ih => rw [sum_Ico_succ_top hj,ih];ring
  rw [ht _ (by decide)]
  norm_num [anti,coef]

#print axioms quad
#print axioms debit
end
end GN53.Narrow
