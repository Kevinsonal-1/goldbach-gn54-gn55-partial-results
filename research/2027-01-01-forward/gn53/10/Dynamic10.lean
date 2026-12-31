import Scale10

namespace Barycenter.BV.Dynamic
open Finset Real Filter
noncomputable section
set_option maxHeartbeats 2400000

lemma budget {g s u v a : ℝ} (hu : 0≤u) (hg : 0≤g) (hs : 0≤ s)
    (h : u+99/100*g*u ≤ v) (ha : a ≤ s*99/100) :
    (s+a*g)*u ≤ s*v := by
  linarith only [mul_le_mul_of_nonneg_left h hs,
    mul_le_mul_of_nonneg_right ha (mul_nonneg hg hu)]

lemma shallow {X : Data} {S : Finset ℕ} {l d r : ℕ} {s : ℝ}
    (h : Ready X) (ok : Valid X S) (hl : l∉S)
    (hu : rate X l ≤ 1/1000) (hs : s≤4)
    (he : |dif X S d r|-remain X S d ≤ base X S d*err (s+5/2*rate X l)) :
    |dif X (insert l S) d r|-remain X (insert l S) d ≤ base X (insert l S) d*err s := by
  have h₁ : actual X (insert l S) d r ≤ actual X S d r := by
    apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => h.2.1 i)
    intro x hx
    obtain ⟨hx,hm,hf⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx,hm,fun i hi => hf i (mem_insert_of_mem hi)⟩
  have h₂ := remain_mono X h (subset_insert l S) d
  have hg : 0 ≤ rate X l := by unfold rate; positivity
  have hpos := positive X h ok d
  have h₃ := mul_le_mul_of_nonneg_left
    (decay (s:=s) (a:=5/2) (b:=2) hg hu (by norm_num) (by norm_num) (by norm_num)) hpos
  have h₄ : 1 ≤ err s := Real.one_le_exp_iff.mpr (by linarith)
  have hb : base X (insert l S) d = base X S d*(1-rate X l) := by
    unfold base
    rw [prod_insert hl];ring
  have h₅ := mul_le_mul_of_nonneg_left h₄
    (mul_nonneg hpos (by linarith : 0≤1-rate X l))
  have h₆ := mul_le_mul_of_nonneg_left h₄ (mul_nonneg hpos hg)
  have hh := le_abs_self (dif X S d r)
  unfold dif at he hh ⊢
  rw [hb,sub_le_iff_le_add,abs_le]
  constructor
  · linarith only [h₅,raw_nonneg X h (insert l S) d r,remain_pos X h (insert l S) d]
  · linarith only [hh,he,h₁,h₂,h₃,h₆]

theorem dynamic {X : Data} {w : ℕ}
    (h : Ready X) (hdX : 0<X.D) (hw : 10000 ≤ w) (hf : From w) (hL : 1000 ≤ log w)
    (S : Finset ℕ) (z d r : ℕ) (s : ℝ) (hz : w≤z) (ok : sharp X S) (hi : ∀ i∈S,i≤z)
    (hd : 0<d) (hr : r.Coprime d) (co : ∀ i∈S,d.Coprime i)
    (hs : 3≤ s) (hv : log d + log ((w^w:ℕ):ℝ) + s*scale S z ≤ log X.D) :
    |dif X S d r|-remain X S d ≤ base X S d*err s := by
  have init : ∀ T : Finset ℕ, ∀ j a : ℕ, ∀ t : ℝ, Valid X T → (∀ i∈T,i≤w) →
      0<j → a.Coprime j → (∀ i∈T,j.Coprime i) → log j+log ((w^w:ℕ):ℝ) ≤ log X.D →
      |dif X T j a|-remain X T j ≤ base X T j*err t := by
    intro T j a t hT ht hj ha hco hh
    have hb : j*w^w ≤ X.D := by
      rw [← Real.log_mul (by positivity) (by positivity)] at hh
      exact_mod_cast (Real.log_le_log_iff (by positivity) (by positivity)).mp hh
    have hc : T.card ≤ w := by
      have sub : T ⊆ Icc 1 w := fun i hi' => mem_Icc.mpr ⟨(hT i hi').1.pos,ht i hi'⟩
      simpa [Nat.card_Icc] using card_le_card sub
    have ht' : ∏ i∈T,i ≤ w^w := by
      refine le_trans (prod_le_prod₀ (fun i _ => Nat.zero_le i) ht) ?_
      rw [prod_const]
      exact Nat.pow_le_pow_right (by omega) hc
    exact (short_exact X h hT j a hj ha hco ((Nat.mul_le_mul_left j ht').trans hb)).trans
      (mul_nonneg (positive X h hT j) (exp_pos _).le)
  have hs0 : 0 ≤ s := by linarith
  have hsmall : log d+log ((w^w:ℕ):ℝ) ≤ log X.D :=
    (le_add_of_nonneg_right (mul_nonneg hs0
      ((Real.log_nonneg (by exact_mod_cast (show 1 ≤ z by omega) : (1:ℝ) ≤ z)).trans
        (scale_low S (by omega))))).trans hv
  clear hs0
  induction S using Finset.induction_on_max generalizing z d r s with
  | empty => exact init _ _ _ _ ok.1 (by simp) hd hr co hsmall
  | insert l S hlt ih =>
    have hl : l∉S := fun h' => lt_irrefl _ (hlt l h')
    by_cases hlow : l≤w
    · exact init _ _ _ _ ok.1 (by
        simp only [forall_mem_insert];exact ⟨hlow,fun i hh => (hlt i hh).le.trans hlow⟩)
        hd hr co hsmall
    have hw' : w ≤ l-1 := by omega
    have hp := ok.1 l (mem_insert_self _ _)
    have ho : sharp X S := ⟨fun i e => ok.1 i (mem_insert_of_mem e),
      fun i e => ok.2 i (mem_insert_of_mem e)⟩
    have hb : ∀ i∈S,i ≤ l-1 := fun i e => by have := hlt i e; omega
    have hc : ∀ i∈S,d.Coprime i := fun i e => co i (mem_insert_of_mem e)
    have hg := ok.2 l (mem_insert_self _ _) (by omega)
    have hg0 : 0 ≤ rate X l := by unfold rate; positivity
    have hu : rate X l ≤ 1/1000 := by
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
    have prev : ∀ a : ℝ, 0≤a → a ≤ s*99/100 →
        |dif X S d r|-remain X S d ≤ base X S d*err (s+a*rate X l) := by
      intro a ha ha'
      apply ih (l-1) _ _ _ hw' ho hb hd hr hc
      all_goals first | exact hsmall | exact le_trans hs (le_add_of_nonneg_right (mul_nonneg ha hg0))
                      | exact (add_le_add le_rfl (budget hpos hg0 (by linarith) ht ha')).trans hv
    by_cases hs' : s≤4
    · exact shallow h ho.1 hl hu hs' (prev _ (by norm_num) (by linarith))
    have hd' := co l (mem_insert_self _ _)
    have hsub : ∀ i∈S,(d*l).Coprime i := fun i e =>
      Nat.Coprime.mul_left (hc i e) ((Nat.coprime_primes hp.1 (ho.1 i e).1).mpr
        (hlt i e).ne')
    have hlpos := hp.1.pos
    have h₁ := scale_low (insert l S) (by omega : 0<z)
    have h₂ : log l ≤ scale (insert l S) z :=
      (Real.log_le_log (by positivity) (by exact_mod_cast hi l (mem_insert_self _ _))).trans h₁
    have h₃ : scale S (l-1) ≤ scale (insert l S) z :=
      (le_add_of_nonneg_right (by positivity)).trans ht
    have h₄ : log ((d*l:ℕ):ℝ) + log ((w^w:ℕ):ℝ) + (s-1)*scale S (l-1) ≤ log X.D := by
      rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
      linarith only [hv,h₂,mul_le_mul_of_nonneg_left h₃ (show 0≤ s-1 by linarith)]
    have h₅ := diff_step X (d:=d) (r:=r) (A:=base X S (d*l)*err (s-1)) h ok.1 hd' hl
    have h₆ : ∀ b∈X.B l, |dif X S (d*l) (Sifting.join d l r b hd')|-remain X S (d*l) ≤
        base X S (d*l)*err (s-1) := by
      intro b h'
      apply ih (l-1) _ _ _ hw' ho hb (Nat.mul_pos hd hp.1.pos)
        (join_prime hd' hr (hp.2.1 b h').2) hsub (by linarith) h₄
      linarith only [h₄,mul_nonneg (show 0≤ s-1 by linarith) hpos]
    have h₇ : base X (insert l S) d = base X S d*(1-rate X l) := by
      unfold base
      rw [prod_insert hl];ring
    refine (h₅ h₆).trans ?_
    rw [← mul_assoc,base_mul X hd' S,h₇]
    linarith only [prev (39/10) (by norm_num) (by linarith),
      mul_le_mul_of_nonneg_left (decay_deep (s:=s) hg0 hu) (positive X h ho.1 d)]
#print axioms dynamic
end
end Barycenter.BV.Dynamic
