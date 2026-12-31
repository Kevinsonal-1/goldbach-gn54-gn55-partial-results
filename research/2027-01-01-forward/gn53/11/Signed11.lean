import Dynamic10
namespace Barycenter.BV.Dynamic
open Finset Real Sifting
noncomputable section
set_option maxHeartbeats 1500000

lemma sharper {x y : ℕ} {S : Finset ℕ} {g : ℝ}
    (hx : 10000<x) (hxy : x≤y) (hf : From (x-1:ℕ)) (hL : 1000 ≤ log x)
    (hpx : Nat.Prime x)
    (hp : ∀ i∈S, Nat.Prime i) (hi : ∀ i∈S, i<x)
    (hg : g ≤ 1001/1000*(1/(x:ℝ))) :
    scale S (x-1) + 997/1000*g*scale S (x-1) ≤ scale (insert x S) y := by
  have hf' : From x := fun t ht => hf t
    ((by exact_mod_cast (show x-1≤x by omega) : ((x-1:ℕ):ℝ) ≤ x).trans ht)
  have h₁ := scale_mono (S:=S) (show 0<x-1 by omega) (show x-1≤x by omega) hf hp
    (fun i h => by have := hi i h; omega)
  have h₂ : scale S (x-1) ≤ log x + 1 :=
    h₁.trans (scale_cap (by omega) hf' hp (fun i h => (hi i h).le))
  have h₃ : 0 ≤ scale S (x-1) :=
    (Real.log_nonneg (by exact_mod_cast (show 1≤x-1 by omega) : (1:ℝ)≤((x-1:ℕ):ℝ))).trans
      (scale_low S (by omega))
  have h₄ : 997/1000*g*scale S (x-1) ≤ log x/(c₀*x) := by
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hg (by norm_num : (0:ℝ) ≤ 997/1000))
      h₂ h₃ (by positivity)).trans ?_
    have : (0:ℝ)<x := by positivity
    unfold c₀
    field_simp
    linarith
  have hne : x∉S := fun h => lt_irrefl _ (hi x h)
  refine le_trans ?_ (scale_mono (S:=insert x S) (by omega) hxy hf'
    (by simp only [forall_mem_insert];exact ⟨hpx,hp⟩)
    (by simp only [forall_mem_insert];exact ⟨le_rfl,fun i h => (hi i h).le⟩))
  have he : scale (insert x S) x = scale S x + log x/(c₀*x) := by
    unfold scale
    rw [sum_insert hne,add_div]
    ring
  rw [he]
  exact add_le_add h₁ h₄

lemma signed_step {X : Data} {d l r : ℕ} {S : Finset ℕ} (h : Ready X)
    (ok : Valid X (insert l S)) (co : d.Coprime l) (hl : l∉S) {σ u v w : ℝ}
    (hx : u+rate X l*v ≤ (1-rate X l)*w)
    (hs : σ*dif X S d r-remain X S d ≤ base X S d*u)
    (ha : ∀ b∈X.B l, -σ*dif X S (d*l) (join d l r b co)-remain X S (d*l) ≤ base X S (d*l)*v) :
    σ*dif X (insert l S) d r-remain X (insert l S) d ≤ base X (insert l S) d*w := by
  have hv := ok l (mem_insert_self _ _)
  have hlo : Valid X S := fun i hi => ok i (mem_insert_of_mem hi)
  have eq : dif X (insert l S) d r + ∑ b ∈ X.B l, dif X S (d*l) (join d l r b co) =
      dif X S d r := by
    unfold dif
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,base_mul X co]
    have h := actual_split X d r l co (fun b hb => (hv.2.1 b hb).1) S
    unfold base
    rw [prod_insert hl]
    linarith
  have hb : base X (insert l S) d = base X S d*(1-rate X l) := by
    unfold base
    rw [prod_insert hl];ring
  have ht := sum_le_sum ha
  rw [sum_sub_distrib,←mul_sum,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    ←mul_assoc,base_mul X co] at ht
  have hc : ((X.B l).card:ℝ) ≤ 4 := by exact_mod_cast hv.2.2.1
  rw [remain_add X hl,hb]
  linarith only [ht,hs,congrArg (fun t => σ*t) eq,
    mul_le_mul_of_nonneg_right hc (remain_pos X h S (d*l)),
    mul_le_mul_of_nonneg_left hx (positive X h hlo d)]

lemma trivial_low {X : Data} {d r : ℕ} {S : Finset ℕ} (h : Ready X) :
    -(1:ℝ)*dif X S d r-remain X S d ≤ base X S d*1 := by
  have ha : 0 ≤ actual X S d r := sum_nonneg (fun i _ => h.2.1 i)
  unfold dif
  linarith [remain_pos X h S d]

lemma rescale {x g : ℝ} (hx : 1≤x) (hu : x<15) (hg : 0≤g) (ht : g≤1/5000) :
    ∃ y : ℝ, x≤y ∧ y≤x+1/100 ∧ x=(1-g)*y ∧
      y+1/20 ≤ (x+1/20)*(1+997/1000*g) := by
  have hp : 0<1-g := by linarith
  refine ⟨x/(1-g),(le_div_iff₀ hp).mpr ?_,(div_le_iff₀ hp).mpr ?_,
    (mul_div_cancel₀ _ hp.ne').symm,?_⟩
  · nlinarith
  · nlinarith [mul_le_mul hu.le ht hg (by norm_num : (0:ℝ) ≤ 15)]
  rw [←le_sub_iff_add_le,div_le_iff₀ hp]
  have h₁ : 0 ≤ (x+1/20)*(997/1000)*(1-g)-x := by
    have h₂ := mul_le_mul_of_nonneg_left (by linarith : 4999/5000 ≤ 1-g)
      (show 0 ≤ x+1/20 by linarith)
    linarith
  linarith only [mul_nonneg h₁ hg]

#print axioms signed_step
#print axioms rescale
end
end Barycenter.BV.Dynamic
