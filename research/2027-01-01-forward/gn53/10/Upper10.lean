import Dynamic10
namespace Barycenter.BV.Dynamic
open Finset Real
noncomputable section
set_option maxHeartbeats 2000000

def shallowFactor (s : ℝ) := (8*s+1)/s^2

lemma shallow_decay {s g : ℝ} (hs : 0 < s) (hs' : s ≤ 4) (hg : 0≤g) (hu : g≤1/1000) :
    shallowFactor (s+s*99/100*g) ≤ (1-g)*shallowFactor s := by
  have hh : 1+97/100*g ≤ (1-g)*(1+99/100*g)^2 := by
    have h₁ := mul_le_mul_of_nonneg_left hu hg
    have h₂ := mul_le_mul_of_nonneg_left hu (sq_nonneg g)
    linarith only [h₁,h₂,hg]
  unfold shallowFactor
  rw [show s+s*99/100*g = s*(1+99/100*g) by ring,mul_pow,← mul_div_assoc,
      div_le_div_iff₀ (by positivity) (by positivity)]
  have h₁ := mul_le_mul_of_nonneg_left hh (show 0 ≤ 8*s+1 by positivity)
  have h₂ : 8*(s*(1+99/100*g))+1 ≤ (1-g)*(1+99/100*g)^2*(8*s+1) := by
    linarith only [h₁,mul_le_mul_of_nonneg_right hs' hg,hg]
  linarith only [mul_le_mul_of_nonneg_left h₂ (sq_nonneg s)]

lemma shallow_two {s : ℝ} (hs : 0 < s) (hu : s ≤ 401/100) :
    2 ≤ shallowFactor s := by
  rw [shallowFactor,le_div_iff₀ (by positivity)]
  nlinarith

theorem short_upper {X : Data} {w : ℕ}
    (h : Ready X) (hdX : 0<X.D) (hw : 10000 ≤ w) (hf : From w) (hL : 1000 ≤ log w)
    (S : Finset ℕ) (z d r : ℕ) (s : ℝ) (hz : w≤z) (ok : sharp X S) (hi : ∀ i∈S,i≤z)
    (hd : 0<d) (hr : r.Coprime d) (co : ∀ i∈S,d.Coprime i)
    (hs : 0< s) (hu : s ≤ 401/100)
    (hv : log d + log ((w^w:ℕ):ℝ) + s*scale S z ≤ log X.D) :
    actual X S d r - remain X S d ≤ base X S d*shallowFactor s := by
  have hsmall : log d+log ((w^w:ℕ):ℝ) ≤ log X.D :=
    (le_add_of_nonneg_right (mul_nonneg hs.le
      ((Real.log_nonneg (by exact_mod_cast (show 1 ≤ z by omega) : (1:ℝ) ≤ z)).trans
        (scale_low S (by omega))))).trans hv
  have initial (s : ℝ) (hs : 0 < s) (hu : s ≤ 401/100) (T : Finset ℕ) (ok' : Valid X T) (lo : ∀ i∈T,i≤w) (hc : ∀ i∈T,d.Coprime i) :
      actual X T d r - remain X T d ≤ base X T d*shallowFactor s := by
    have hb : d*w^w ≤ X.D := by
      rw [← Real.log_mul (by positivity) (by positivity)] at hsmall
      exact_mod_cast (Real.log_le_log_iff (by positivity) (by positivity)).mp hsmall
    have hh := at_base h ok' (show 1 ≤ w by omega) lo 0 d r hd hr hc (by simpa using hb)
    have h₁ := le_abs_self (dif X T d r)
    unfold dif at hh h₁
    rw [pow_zero] at hh
    linarith only [hh,h₁,mul_le_mul_of_nonneg_left (shallow_two hs hu) (positive X h ok' d)]
  induction S using Finset.induction_on_max generalizing z s with
  | empty => exact initial s hs hu _ ok.1 (by simp) co
  | insert l S hlt ih =>
    by_cases hlow : l≤w
    · exact initial s hs hu _ ok.1 (by
        simp only [forall_mem_insert];exact ⟨hlow,fun i hh => (hlt i hh).le.trans hlow⟩) co
    by_cases hdeep : 4 ≤ s
    · have h₁ := dynamic h hdX hw hf hL _ z d r s hz ok hi hd hr co (by linarith) hv
      have h₂ := le_abs_self (dif X (insert l S) d r)
      have he : err s ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hb := positive X h ok.1 d
      unfold dif at h₁ h₂
      linarith only [h₁,h₂,mul_le_mul_of_nonneg_left he hb,
        mul_le_mul_of_nonneg_left (shallow_two hs hu) hb]
    have hw' : w ≤ l-1 := by omega
    have hp := ok.1 l (mem_insert_self _ _)
    have ho : sharp X S := ⟨fun i e => ok.1 i (mem_insert_of_mem e),
      fun i e => ok.2 i (mem_insert_of_mem e)⟩
    have hb : ∀ i∈S,i ≤ l-1 := fun i e => by have := hlt i e; omega
    have hc : ∀ i∈S,d.Coprime i := fun i e => co i (mem_insert_of_mem e)
    have hg := ok.2 l (mem_insert_self _ _) (by omega)
    have hg0 : 0 ≤ rate X l := by unfold rate; positivity
    have hg' : rate X l ≤ 1/1000 := by
      have h₁ : (10000:ℝ)< l := by exact_mod_cast (show 10000< l by omega)
      refine hg.trans ?_
      rw [← mul_div_assoc,mul_one,div_le_iff₀ (by linarith : (0:ℝ)< l)]
      linarith
    have ht := step (by omega : 10000< l) (hi _ (mem_insert_self _ _))
      (fun a h' => hf a ((by exact_mod_cast hw' : (w:ℝ) ≤ ((l-1:ℕ):ℝ)).trans h'))
      (hL.trans (Real.log_le_log (by positivity) (by exact_mod_cast (show w≤ l by omega))))
      hp.1 (fun i e => (ho.1 i e).1) hlt hg
    have hpos : 0 ≤ scale S (l-1) :=
      (Real.log_nonneg (by exact_mod_cast (show 1≤ l-1 by omega) : (1:ℝ)≤((l-1:ℕ):ℝ))).trans
        (scale_low S (by omega))
    have hd' := (add_le_add le_rfl (budget hpos hg0 hs.le ht le_rfl)).trans hv
    have hupper : s+s*99/100*rate X l ≤ 401/100 := by nlinarith
    have h₁ : actual X (insert l S) d r ≤ actual X S d r := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => h.2.1 i)
      intro x hx
      obtain ⟨hx,hm,hf⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hx,hm,fun i hi => hf i (mem_insert_of_mem hi)⟩
    have h₂ := remain_mono X h (subset_insert l S) d
    have h₃ : base X (insert l S) d = base X S d*(1-rate X l) := by
      unfold base
      rw [prod_insert (show l∉S from fun h' => lt_irrefl _ (hlt l h'))];ring
    have h₄ := ih (l-1) _ hw' ho hb hc (by positivity) hupper hd'
    have h₅ := mul_le_mul_of_nonneg_left (shallow_decay hs (by linarith) hg0 hg')
      (positive X h ho.1 d)
    rw [h₃]
    linarith only [h₁,h₂,h₄,h₅]
#print axioms short_upper
end
end Barycenter.BV.Dynamic
