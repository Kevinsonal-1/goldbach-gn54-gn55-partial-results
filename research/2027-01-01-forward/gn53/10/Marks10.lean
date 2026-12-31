import Rich10
namespace Barycenter.BV.Dynamic.Rich
open Filter Sifting Finset Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

lemma coeff_bound {X : Data} {z l : ℕ} (h : Fits X z) (hl : l∈mediumSet z) :
    penalty z l * onRoot X z l ≤ mass0 X z * (cost (ratio z l)*rate X l) +
      10*(4*remain X z.primesLE l) := by
  obtain ⟨hp,hz,hu⟩ := mid_info hl
  have hv := h.good.1 l (mem_sdiff.mp hl).1
  have co := Nat.coprime_one_left l
  have he : onRoot X z l =
      ∑ b ∈ X.B l, actual X z.primesLE (1*l) (join 1 l 0 b co) := by
    unfold onRoot stock actual
    rw [← sum_fiberwise_eq_sum_filter _ (X.B l) (fun x => x%l)]
    exact sum_congr rfl fun b hb => by rw [subpool co (hv.2.1 b hb).1]
  have hc (i : ℕ) (hi : i∈z.primesLE) : (1*l).Coprime i := by
    obtain ⟨h,hp'⟩ := Nat.mem_primesLE.mp hi
    rw [one_mul]
    exact (Nat.coprime_primes hp hp').mpr (by omega)
  have ht := h.size
  have hpen : penalty z l ≤ 10 := sub_le_self _ (ratio_bounds (by omega) hp.pos hu).1
  have hh (b : ℕ) (hb : b∈X.B l) :
      penalty z l*actual X z.primesLE (1*l) (join 1 l 0 b co) ≤
      base X z.primesLE (1*l)*cost (ratio z l)+10*remain X z.primesLE (1*l) := by
    have hh := h.control.1 (1*l) _ (by omega)
      (join_prime co (by decide : Nat.Coprime 0 1) (hv.2.1 b hb).2) hc (by omega)
    rw [one_mul] at hh ⊢
    linarith only [hh,mul_le_mul_of_nonneg_right hpen (remain_pos X h.ready z.primesLE l)]
  rw [he,mul_sum]
  have hsum := sum_le_sum hh
  rw [sum_const,nsmul_eq_mul,mul_add,← mul_assoc,base_mul X co] at hsum
  refine hsum.trans (add_le_add (le_of_eq (by unfold mass0;ring)) ?_)
  rw [one_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (by exact_mod_cast hv.2.2.1) (remain_pos X h.ready _ _)) (by norm_num)

lemma weighted_sum {X : Data} {z : ℕ} (h : Fits X z) :
    (∑ l∈mediumSet z, penalty z l * onRoot X z l) ≤ 1733/100 * mass0 X z := by
  have hz := h.size
  have hu := cost_sum (mediumSet z) hz h.pnt h.logLarge
    (fun _ hi => (mid_info hi).1) (fun _ hi => (mid_info hi).2.1) (fun _ hi => (mid_info hi).2.2)
  have hf : ∑ i∈mediumSet z, cost (ratio z i)*rate X i ≤
      1001/1000 * (∑ i∈mediumSet z, cost (ratio z i)*(1/(i:ℝ))) := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [mul_left_comm (1001/1000:ℝ)]
    exact mul_le_mul_of_nonneg_left (h.good.2 i (mem_sdiff.mp hi).1
      (by have := (mid_info hi).2.1; omega)) (by linarith [cost_lo (ratio z i)])
  have hd : ∑ i∈mediumSet z, cost (ratio z i)*rate X i ≤ 17328/1000 := by linarith
  have he := rem_sum h.ready z.primesLE (mediumSet z) disjoint_sdiff
  rw [show z.primesLE ∪ mediumSet z = (z^10).primesLE from union_sdiff_of_subset (mid_sub (by omega))] at he
  refine (sum_le_sum (fun i hi => coeff_bound h hi)).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  linarith only [h.error,he,mul_le_mul_of_nonneg_left hd h.live.le,h.live]

def price (B : ℕ → Finset ℕ) (z i : ℕ) := ∑ l∈marks B z i id, penalty z l

lemma swap_price (X : Data) (z : ℕ) :
    (∑ i∈stock X z, price X.B z i * X.f i) =
    ∑ l∈mediumSet z, penalty z l * onRoot X z l := by
  unfold price onRoot marks
  simp only [sum_filter,sum_mul,mul_sum,mul_ite,ite_mul,mul_zero,zero_mul,id_eq]
  rw [sum_comm]

def kept (X : Data) (z : ℕ) := (stock X z).filter fun i =>
  0 < X.f i ∧ price X.B z i < 177/10 ∧ ∀ l∈mediumSet z, i%(l*l) ∉ X.B (l*l)

lemma retain {X : Data} {z : ℕ} (h : Fits X z)
    (sq : ∑ l∈mediumSet z, onRoot X z (l*l) ≤ mass0 X z/10000) :
    mass0 X z ≤ 55 * ∑ i∈kept X z, X.f i := by
  let g := fun i => marks X.B z i (fun l => l*l)
  have ineq (i : ℕ) (hi : i ∈ stock X z) :
      177/10 * X.f i ≤ price X.B z i*X.f i + 177/10*((g i).card*X.f i) +
        177/10*(if i ∈ kept X z then X.f i else 0) := by
    have hp := h.ready.2.1 i
    have h₀ : 0 ≤ price X.B z i := by
      refine sum_nonneg fun l hl => ?_
      obtain ⟨hpr,_,hu⟩ := mid_info (mem_filter.mp hl).1
      exact sub_nonneg.mpr (ratio_bounds (by have := h.size; omega) hpr.pos hu).2
    have h1 : 0 ≤ price X.B z i*X.f i := by positivity
    have h2 : 0 ≤ (g i).card*X.f i := by positivity
    split
    · linarith
    rename_i hm
    by_cases hz : 0 < X.f i
    · by_cases hf : price X.B z i < 177/10
      · have hg : (g i).Nonempty := by
          by_contra hem
          exact hm (mem_filter.mpr ⟨hi,hz,hf,fun l hl hh =>
            hem ⟨l,mem_filter.mpr ⟨hl,hh⟩⟩⟩)
        have h₁ : (1:ℝ) ≤ (g i).card := by exact_mod_cast card_pos.mpr hg
        linarith [mul_le_mul_of_nonneg_right h₁ hp]
      linarith [mul_le_mul_of_nonneg_right (not_lt.mp hf) hp]
    linarith
  have hh := sum_le_sum ineq
  unfold g at hh
  have he : (stock X z).filter (fun i => i ∈ kept X z) = kept X z := by
    ext i
    exact mem_filter.trans (and_iff_right_of_imp fun hi => (mem_filter.mp hi).1)
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← sum_filter,he,swap_price,swap] at hh
  have hlo := h.control.2
  have hr := remain_mono X h.ready (mid_sub (by have := h.size;omega : 1≤z)) 1
  have hep := h.error
  have hsum := weighted_sum h
  have hp := h.live
  change 999/1000*mass0 X z ≤ (∑ i∈stock X z, X.f i) + _ at hlo
  linarith only [hh,hlo,hr,hep,hsum,sq,hp]

#print axioms weighted_sum
#print axioms retain
end
end Barycenter.BV.Dynamic.Rich
