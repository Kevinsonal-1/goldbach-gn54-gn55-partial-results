import Base9

namespace Barycenter.BV.Dynamic
open Finset Real
noncomputable section
set_option maxHeartbeats 1600000

def scale (S : Finset ℕ) (x : ℕ) : ℝ :=
  log x + (∑ p∈S, log p)/(c₀*x)

lemma cpos : 0 < c₀ := by unfold c₀; norm_num

lemma scale_low {x : ℕ} (S : Finset ℕ) (_hx : 0<x) : log x ≤ scale S x := by
  unfold scale
  have h : 0 ≤ ∑ p∈S, log (p:ℝ) := by
    apply sum_nonneg
    intro p _
    by_cases hp : p = 0
    · simp [hp]
    exact log_nonneg (by exact_mod_cast (show 1≤p by omega))
  exact le_add_of_nonneg_right (div_nonneg h (mul_nonneg cpos.le (Nat.cast_nonneg _)))

lemma scale_cap {x : ℕ} {S : Finset ℕ} (hx : 0<x) (hf : From x)
    (hp : ∀ i∈S, Nat.Prime i) (hi : ∀ i∈S, i≤x) : scale S x ≤ log x + 1 := by
  unfold scale
  refine add_le_add le_rfl ?_
  rw [div_le_iff₀ (mul_pos cpos (by positivity : (0:ℝ)<x)),one_mul]
  exact theta_bound S (hf _ le_rfl) hp (fun i h => by exact_mod_cast hi i h)

lemma scale_mono {x y : ℕ} {S : Finset ℕ} (hx : 0<x) (hxy : x≤y)
    (hf : From x) (hp : ∀ i∈S, Nat.Prime i) (hi : ∀ i∈S, i≤x) :
    scale S x ≤ scale S y := by
  let m := ∑ p∈S, log (p:ℝ)
  have h₀ : (0:ℝ)<x := by positivity
  have h₁ : (x:ℝ) ≤ y := by exact_mod_cast hxy
  have h₂ := h₀.trans_le h₁
  have h₃ := Real.log_le_sub_one_of_pos (div_pos h₀ h₂)
  rw [Real.log_div h₀.ne' h₂.ne'] at h₃
  have hb : m ≤ c₀*x := theta_bound S (hf _ le_rfl) hp (fun i h => by exact_mod_cast hi i h)
  have h₄ : m/(c₀*x) - m/(c₀*y) ≤ 1-(x:ℝ)/y := by
    have := cpos
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr h₁)]
  change log x + m/(c₀*x) ≤ log y + m/(c₀*y)
  linarith only [h₃,h₄]

lemma step {x y : ℕ} {S : Finset ℕ} {g : ℝ}
    (hx : 10000<x) (hxy : x≤y) (hf : From (x-1:ℕ)) (hL : 1000 ≤ log x)
    (hpx : Nat.Prime x)
    (hp : ∀ i∈S, Nat.Prime i) (hi : ∀ i∈S, i<x)
    (hg : g ≤ 1001/1000*(1/(x:ℝ))) :
    scale S (x-1) + 99/100*g*scale S (x-1) ≤ scale (insert x S) y := by
  have hf' : From x := fun t ht => hf t
    ((by exact_mod_cast (show x-1≤x by omega) : ((x-1:ℕ):ℝ) ≤ x).trans ht)
  have h₁ := scale_mono (S:=S) (show 0<x-1 by omega) (show x-1≤x by omega) hf hp
    (fun i h => by have := hi i h; omega)
  have h₂ : scale S (x-1) ≤ log x + 1 :=
    h₁.trans (scale_cap (by omega) hf' hp (fun i h => (hi i h).le))
  have h₃ : 0 ≤ scale S (x-1) :=
    (Real.log_nonneg (by exact_mod_cast (show 1≤x-1 by omega) : (1:ℝ)≤((x-1:ℕ):ℝ))).trans
      (scale_low S (by omega))
  have h₄ : 99/100*g*scale S (x-1) ≤ log x/(c₀*x) := by
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hg (by norm_num : (0:ℝ) ≤ 99/100))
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

def err (s : ℝ) := exp (4-s)

lemma decay {s g a b : ℝ} (hg : 0≤g) (hu : g≤1/1000)
    (ha : 0≤a) (hb : b≤a) (hs : b+a*a/1000 ≤ a) :
    err (s+a*g) ≤ (1-b*g)*err s := by
  have he : err (s+a*g)*exp (a*g) = err s := by
    unfold err
    rw [← Real.exp_add]
    ring_nf
  have hpos : 0 < err (s+a*g) := Real.exp_pos _
  have h₁ := (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a*g)) hpos.le).trans_eq he
  have h₂ : 1 ≤ (1-b*g)*(a*g+1) := by
    have h₃ := mul_le_mul_of_nonneg_right hb (mul_nonneg ha hg)
    have h₄ := mul_le_mul_of_nonneg_left hu (sq_nonneg a)
    have h₅ : 0 ≤ a-b-b*a*g := by linarith
    linarith only [mul_nonneg hg h₅]
  have h₃ : 0 ≤ 1-b*g := nonneg_of_mul_nonneg_left (by linarith : 0 ≤ (1-b*g)*(a*g+1))
    (by positivity)
  linarith only [mul_le_mul_of_nonneg_left h₁ h₃,mul_le_mul_of_nonneg_left h₂ hpos.le]

lemma decay_deep {s g : ℝ} (hg : 0≤g) (hu : g≤1/1000) :
    err (s+39/10*g) + g*err (s-1) ≤ (1-g)*err s := by
  have he : err (s-1) ≤ 11/4*err s := by
    unfold err
    rw [show 4-(s-1) = 1+(4-s) by ring,Real.exp_add]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_d9]) (by positivity)
  have h₁ := decay (s:=s) (a:=39/10) (b:=15/4) hg hu (by norm_num) (by norm_num) (by norm_num)
  linarith only [h₁,mul_le_mul_of_nonneg_left he hg]

#print axioms step
#print axioms decay_deep
end
end Barycenter.BV.Dynamic
