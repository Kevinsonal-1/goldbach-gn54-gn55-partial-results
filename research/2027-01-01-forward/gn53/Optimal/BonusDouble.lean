import Bonus
import Almost
-- Same long-band comparison as Almost.lean, now exploiting primality of every p.
namespace GN53.Slots
open Finset Filter Packets
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
def bonus_misses (k : ℕ) := misses k (boosted 1 k) (fun _ => True)
theorem bonus_subset {k : ℕ} (hk : 2200 ≤ k) (hh : 1 ≤ height k) :
    bonus_misses k ⊆ BulkCircle.holes (XL k) := by
  intro n hn
  obtain ⟨hi,he,hfail⟩ := mem_filter.mp hn
  have hx : n ∈ BulkCircle.target (XL k) := by
    unfold BulkCircle.target XL
    rw [show 2*(2:ℕ)^k/2 = 2^k by omega]
    exact mem_filter.mpr ⟨hi,he⟩
  let A := BulkCircle.good (XL k) n
  have hA : ∀ p ∈ A, 4*len k < p ∧ p ≤ 5*len k+1 ∧ p.Prime ∧ (n-p).Prime := by
    intro p hp
    obtain ⟨_,hl,hu,hp',hq⟩ := mem_filter.mp hp
    change p ≤ 4*len k + len k + 1 at hu
    exact ⟨hl,by omega,hp',hq⟩
  have hb : InBand k A := fun p hp => ⟨(hA p hp).1,(hA p hp).2.1⟩
  have hsmall : 49*A.card*(k+1)^2 ≤ len k := by
    by_contra! h
    have hmass : len k ≤ 49*(k+1)^2*A.card := by
      linarith only [h,Nat.zero_le (A.card*(k+1)^2)]
    obtain ⟨_,_,p,hp,_,hg⟩ := improved_pool hk (by decide : 0<1) hh (by decide) hmass hb (fun x hx => (hA x hx).2.2.1)
    apply hfail
    refine ⟨p,?_,trivial,hg⟩
    intro i hi'
    obtain ⟨hl,hu⟩ := bounds hk hb (hp i hi').1
    exact ⟨hl,hu,hA _ (hp i hi').1⟩
  have hlog : Real.log (XL k:ℝ) ≤ 7/10*((k:ℝ)+1) := by
    unfold XL
    rw [← pow_succ',Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Nat.cast_add,Nat.cast_one]
    nlinarith [Real.log_two_lt_d9,Nat.cast_nonneg (α:=ℝ) k]
  have hpos : 0 ≤ Real.log (XL k:ℝ) := Real.log_nonneg
    (by exact_mod_cast (show 0 < XL k by unfold XL; positivity))
  refine mem_filter.mpr ⟨hx,?_⟩
  have hc : 49*((A).card:ℝ)*((k:ℝ)+1)^2 ≤ (len k:ℝ) := by
    exact_mod_cast hsmall
  change ((A).card:ℝ)*Real.log (XL k:ℝ)^2 ≤ (len k:ℝ)/100
  linarith only [hc,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos hlog 2)
    (Nat.cast_nonneg (A).card : (0:ℝ) ≤ _)]


theorem bonus_double (e : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ, 2200 ≤ K ∧ ∀ k ≥ K,
      
      ((bonus_misses k).card:ℝ) * ((k:ℝ)+1)^e ≤ C * (2:ℝ)^k := by
  obtain ⟨C,hC,hbound⟩ := BulkCircle.band_bound e
  obtain ⟨X,hX⟩ := Filter.eventually_atTop.mp hbound
  refine ⟨2^e*C*2,by positivity,max 2200 X,le_max_left _ _,?_⟩
  intro k hk
  have hk' : 2200 ≤ k := by omega
  have hu : X ≤ 2*2^k :=
    le_trans ((by omega : X ≤ k).trans (Nat.lt_two_pow_self).le) (by omega)
  have hs : bonus_misses k ⊆ BulkCircle.holes (2*2^k) := bonus_subset hk' (by have hl := Nat.le_log_of_pow_le (by decide : 1 < 2) (show 2^4 ≤ k by omega); have hm := Nat.le_log_of_pow_le (by decide : 1 < 2) (show 2^2 ≤ Nat.log 2 k by omega); unfold height; omega)
  have hl : (k:ℝ)+1 ≤ 2*Real.log ((2*2^k:ℕ):ℝ) := by
    rw [← pow_succ',Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Nat.cast_add,Nat.cast_one]
    nlinarith [Real.log_two_gt_d9,Nat.cast_nonneg (α:=ℝ) k]
  calc
    _ ≤ ((BulkCircle.holes (2*2^k)).card:ℝ) * (2*Real.log ((2*2^k:ℕ):ℝ))^e :=
      mul_le_mul (Nat.cast_le.mpr (card_le_card hs)) (pow_le_pow_left₀ (by positivity) hl _)
        (by positivity) (by positivity)
    _ = (2:ℝ)^e * (((BulkCircle.holes (2*2^k)).card:ℝ) *
        (Real.log ((2*2^k:ℕ):ℝ))^e) := by rw [mul_pow]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (hX _ hu) (by positivity :
      (0:ℝ) ≤ 2^e)).trans_eq (by push_cast; ring)


#print axioms bonus_double
end
end GN53.Slots
