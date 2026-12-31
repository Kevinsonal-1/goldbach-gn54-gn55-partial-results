import Est11
import Signed11
/- Refines the large-prime induction of tenth/Dynamic10.lean by splitting signs. -/
namespace Barycenter.BV.Dynamic
open Finset Real Sifting GN53.Net
noncomputable section
set_option maxHeartbeats 2500000

def Dual (X : Data) (S : Finset ℕ) (d r : ℕ) (s : ℝ) : Prop :=
  (1:ℝ)*dif X S d r-remain X S d ≤ base X S d*fee U s ∧
  -(1:ℝ)*dif X S d r-remain X S d ≤ base X S d*fee V s

theorem dual {X : Data} {w : ℕ}
    (h : Ready X) (hdX : 0<X.D) (hw : 10000 ≤ w) (hf : From w) (hL : 1000 ≤ log w)
    (S : Finset ℕ) (z d r : ℕ) (s : ℝ) (hz : w≤z) (ok : sharp X S) (hi : ∀ i∈S,i≤z)
    (hd : 0<d) (hr : r.Coprime d) (co : ∀ i∈S,d.Coprime i)
    (hs : 1≤ s) (hsu : s<15+1/100) (hv : log d + log ((w^w:ℕ):ℝ) + (s+1/20)*scale S z ≤ log X.D) :
    Dual X S d r s := by
  have init : ∀ T : Finset ℕ, ∀ j a : ℕ, ∀ t : ℝ, 0 ≤ t → Valid X T → (∀ i∈T,i≤w) →
      0<j → a.Coprime j → (∀ i∈T,j.Coprime i) → log j+log ((w^w:ℕ):ℝ) ≤ log X.D →
      Dual X T j a t := by
    intro T j a t ht0 hT ht hj ha hco hh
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
    have hh := short_exact X h hT j a hj ha hco ((Nat.mul_le_mul_left j ht').trans hb)
    constructor
    · linarith only [le_abs_self (dif X T j a),hh,mul_nonneg (positive X h hT j) (fee_pos U ht0)]
    linarith only [neg_le_abs (dif X T j a),hh,mul_nonneg (positive X h hT j) (fee_pos V ht0)]
  have hs0 : 0 ≤ s+1/20 := by linarith
  have hsmall : log d+log ((w^w:ℕ):ℝ) ≤ log X.D :=
    (le_add_of_nonneg_right (mul_nonneg hs0
      ((Real.log_nonneg (by exact_mod_cast (show 1 ≤ z by omega) : (1:ℝ) ≤ z)).trans
        (scale_low S (by omega))))).trans hv
  clear hs0
  induction S using Finset.induction_on_max generalizing z d r s with
  | empty => exact init _ _ _ _ (by linarith) ok.1 (by simp) hd hr co hsmall
  | insert l S hlt ih =>
    by_cases htall : 15 ≤ s
    · have h₁ := dynamic h hdX hw hf hL _ _ _ _ _ hz ok hi hd hr co
        (by linarith : 3 ≤ s+1/20) hv
      obtain ⟨hu,hv'⟩ := GN53.Net.tail htall hsu
      change err (s+1/20) ≤ _ at hu hv'
      constructor
      · linarith only [le_abs_self (dif X (insert l S) d r),h₁,
          mul_le_mul_of_nonneg_left hu (positive X h ok.1 d)]
      linarith only [neg_le_abs (dif X (insert l S) d r),h₁,
        mul_le_mul_of_nonneg_left hv' (positive X h ok.1 d)]
    have hl : l∉S := fun h' => lt_irrefl _ (hlt l h')
    by_cases hlow : l≤w
    · exact init _ _ _ _ (by linarith) ok.1 (by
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
    have hu : rate X l ≤ 1/5000 := by
      have h₁ : (10000:ℝ)< l := by exact_mod_cast (show 10000< l by omega)
      refine hg.trans ?_
      rw [← mul_div_assoc,mul_one,div_le_iff₀ (by linarith : (0:ℝ)< l)]
      linarith
    have ht := sharper (by omega : 10000< l) (hi _ (mem_insert_self _ _))
      (fun a h' => hf a ((by exact_mod_cast hw' : (w:ℝ) ≤ ((l-1:ℕ):ℝ)).trans h'))
      (hL.trans (Real.log_le_log (by positivity) (by exact_mod_cast (show w≤ l by omega))))
      hp.1 (fun i e => (ho.1 i e).1) hlt hg
    have hpos : 0 ≤ scale S (l-1) :=
      (Real.log_nonneg (by exact_mod_cast (show 1≤ l-1 by omega) : (1:ℝ)≤((l-1:ℕ):ℝ))).trans
        (scale_low S (by omega))
    obtain ⟨y,hxy,hy,he,hy'⟩ := rescale hs (by linarith) hg0 hu
    have hb' : log d + log ((w^w:ℕ):ℝ) + (y+1/20)*scale S (l-1) ≤ log X.D := by
      linarith only [mul_le_mul_of_nonneg_right hy' hpos,hv,
        mul_le_mul_of_nonneg_left ht (by linarith : 0 ≤ s+1/20)]
    have prev : Dual X S d r y := by
      apply ih (l-1) _ _ _ hw' ho hb hd hr hc
      all_goals first | exact hsmall | exact hb' | linarith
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
    have aux (hh : 2 ≤ s) (b : ℕ) (h' : b∈X.B l) :
        Dual X S (d*l) (Sifting.join d l r b hd') (s-1) := by
      have h₄ : log ((d*l:ℕ):ℝ) + log ((w^w:ℕ):ℝ) + (s-1+1/20)*scale S (l-1) ≤ log X.D := by
        rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
        linarith only [hv,h₂,mul_le_mul_of_nonneg_left h₃ (show 0≤ s-1+1/20 by linarith)]
      apply ih (l-1) _ _ _ hw' ho hb (Nat.mul_pos hd hp.1.pos)
        (join_prime hd' hr (hp.2.1 b h').2) hsub
      all_goals first | exact h₄ | linarith only [hh,hsu] |
        linarith only [h₄,mul_nonneg (show 0≤ s-1+1/20 by linarith) hpos]
    constructor
    · refine signed_step h ok.1 hd' hl (upper_step hs (by linarith) hxy hy he) prev.1 ?_
      intro b h'
      split
      · exact trivial_low h
      exact (aux (by linarith) b h').2
    by_cases hlow : s<2
    · exact (trivial_low h).trans (mul_le_mul_of_nonneg_left
        (lower_easy hs hlow) (positive X h ok.1 d))
    have h₂' : 2 ≤ s := by linarith
    refine signed_step h ok.1 hd' hl (lower_step h₂' (by linarith) hxy hy he) prev.2 ?_
    intro b h'
    rw [neg_neg]
    exact (aux h₂' b h').1

#print axioms dual
end
end Barycenter.BV.Dynamic
