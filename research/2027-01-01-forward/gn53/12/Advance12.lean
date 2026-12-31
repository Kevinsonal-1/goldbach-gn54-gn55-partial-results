import Arc12
namespace GN53.Arc
open Finset
open scoped Classical
set_option maxHeartbeats 1500000

lemma advance {a b δ n B H x : ℤ} (hn : 0<n) (hu : n≤B*H) (hB : 0<B)
    (ha : |a|≤2*B) (hδ : 8*B^2<δ) (hs : 2*δ≤H) (he : a*x-b*n=δ)
    (M : ℤ) (hM : 0≤M) (hm : M+H≤n) (w : ℤ) :
    ∃ j : ℤ, 0≤j ∧ j≤2*B ∧ 2*|j*(H/δ)*a|≤H ∧
      M≤( (w+j*(H/δ)*a)*x)%n ∧ ( (w+j*(H/δ)*a)*x)%n<M+H := by
  have hp : 0<δ := lt_trans (by positivity) hδ
  have hH : 0<H := by omega
  let t := H/δ
  let s := t*δ
  have h₁ : s≤H := Int.ediv_mul_le H hp.ne'
  have h₂ : H<2*s := by
    have h := Int.emod_lt_of_pos H hp
    have hh := Int.emod_add_ediv_mul H δ
    unfold s t
    omega
  have h₃ : 0<s := by omega
  have ht : 0<t := pos_of_mul_pos_left h₃ hp.le
  let y := M-w*x-1
  let e := y%n
  have he₀ : 0≤e := Int.emod_nonneg _ hn.ne'
  have he₁ : e<n := Int.emod_lt_of_pos _ hn
  let j := e/s+1
  have hj : 0<j := by
    have := Int.ediv_nonneg he₀ h₃.le
    unfold j; omega
  have hu' : j≤2*B := by
    have h₄ := Int.ediv_mul_le e h₃.ne'
    have h₅ := mul_lt_mul_of_pos_left h₂ hB
    have h₆ : e/s<2*B := lt_of_mul_lt_mul_right (by linarith) h₃.le
    unfold j;omega
  refine ⟨j,hj.le,hu',?_,?_⟩
  · rw [abs_mul,abs_mul,abs_of_pos hj,abs_of_pos ht]
    have h₄ := mul_le_mul hu' ha (abs_nonneg _) (by positivity)
    have h₅ := mul_le_mul_of_nonneg_right (show 2*(j*|a|)≤δ by linarith) ht.le
    unfold s at h₁
    unfold t at *
    linarith only [h₁,h₅]
  have h₄ : e<j*s ∧ j*s≤e+s := by
    have h₇ := Int.emod_add_ediv_mul e s
    have h₈ := Int.emod_nonneg e h₃.ne'
    have := Int.emod_lt_of_pos e h₃
    unfold j;rw [add_mul,one_mul];omega
  let v := M+j*s-e-1
  have hv : M≤v ∧ v<M+H := by unfold v;omega
  have he' : (w+j*t*a)*x=v+(j*t*b-y/n)*n := by
    have hh : e+y/n*n=M-w*x-1 := Int.emod_add_ediv_mul y n
    unfold v s
    linarith only [hh,congrArg (fun u:ℤ => j*t*u) he]
  change M≤((w+j*t*a)*x)%n ∧ ((w+j*t*a)*x)%n<M+H
  rw [he',Int.add_mul_emod_self_right,Int.emod_eq_of_lt (by omega : 0≤v) (by omega)]
  exact hv

#print axioms advance
end GN53.Arc
