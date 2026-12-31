import MaxDouble
namespace GN53.Slots
open Finset Packets
set_option maxHeartbeats 1500000

theorem excess_bound {k n d : ℕ} {p : ℕ → ℕ} (hk : 2200 ≤ k)
    (hn : 2^k ≤ n) (hu : n < 2*2^k) (hg : Gap k n d p) :
    d ≤ slots k + 3*Nat.log 3 k + 14 := by
  have hc := packing (by omega) (Nat.lt_two_pow_self.le.trans hn) hg
  have hpow : 3^(Nat.log 3 k+d) ≤ 3*2^k := by
    rw [pow_add]
    exact (Nat.mul_le_mul_right _ (Nat.pow_log_le_self 3 (by omega : k≠0))).trans
      (hc.trans (by omega))
  have hlt := Nat.lt_pow_succ_log_self (b:=3) (by decide) (2^k)
  have ht := hpow.trans_lt (Nat.mul_lt_mul_of_pos_left hlt (by decide : 0 < 3))
  rw [←pow_succ'] at ht
  have hi : Nat.log 3 k+d < (Nat.log 3 (2^k)).succ.succ := by
    by_contra! h
    exact ht.not_ge (Nat.pow_le_pow_right (by decide) h)
  have := loss_four hk
  omega

theorem covers_original_size {k : ℕ} (hk : 2200 ≤ k) : k/3 ≤ slots k := by
  obtain ⟨_,ha,hb⟩ := arithmetic hk
  have h := (Nat.mul_le_mul_left (16*(k+1))
    (Nat.mul_le_mul_left 4 (scale_bounds k).1.le)).trans
      ((Nat.mul_le_mul_left (16*(k+1)) ha).trans hb)
  apply Nat.le_log_of_pow_le (by decide)
  apply (Nat.le_div_iff_mul_le (by unfold factor; positivity)).mpr
  have ht : 3^(k/3) = (3:ℕ)^(k/3-2)*9 := by
    rw [show (9:ℕ) = 3^2 by decide,← pow_add,Nat.sub_add_cancel (by omega)]
  rw [ht]
  unfold factor
  unfold scale at h
  have hs := Nat.mul_le_mul_right ((k+1)^4*3^(k/3-2)) (show 18 ≤ k+1 by omega)
  linarith only [h,hs]

lemma gap_prefix {k n t d : ℕ} {p : ℕ → ℕ} (ht : t ≤ d) (hg : Gap k n d p) : Gap k n t p := by
  intro f g hb he
  let pad := fun (u : ℕ → ℕ) (i : ℕ) => if i < t then u i else 0
  have hh (u : ℕ → ℕ) : code n t p u = code n d p (pad u) := by
    unfold code
    congr 1
    calc
      _ = ∑ i ∈ range t, value n (p i) (pad u i) := by
        refine sum_congr rfl fun i hi => ?_
        simp [pad,mem_range.mp hi]
      _ = _ := by
        refine sum_subset (range_mono ht) ?_
        intro i _ hi
        simp [pad,show ¬ i < t by simpa using hi,value]
  rw [hh f,hh g]
  apply hg
  · intro i _
    by_cases hi : i < t
    · simpa [pad,hi] using hb i hi
    · simp [pad,hi]
  · obtain ⟨i,hi,hne⟩ := he
    exact ⟨i,hi.trans_le ht,by simpa [pad,hi] using hne⟩

-- Only a per-row implication. No assertion that the exceptional set is empty.
theorem row_target {k n d : ℕ} (hk : 2200 ≤ k) (hd : slots k ≤ d)
    (h : feasible k n (doubleRule k n) d) : GN53.target k n := by
  obtain ⟨p,hp,hg⟩ := h
  have hsize := (covers_original_size hk).trans hd
  exact ⟨p,fun i hi => hp i (hi.trans_le hsize),gap_prefix hsize hg⟩
#print axioms excess_bound
#print axioms covers_original_size
#print axioms row_target
end GN53.Slots

