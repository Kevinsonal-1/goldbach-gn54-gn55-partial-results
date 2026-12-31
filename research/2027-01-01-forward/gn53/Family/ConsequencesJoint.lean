import GroupsJoint
namespace GN53.Slots.Joint
open Finset Packets Packets.Chen Filter
open scoped Topology
set_option maxHeartbeats 1800000

theorem count_lower (k : ℕ) : slots k ≤ count k := Nat.le_add_right _ _

theorem extra : Tendsto (fun k => count k - slots k) atTop atTop := by
  refine tendsto_atTop.2 ?_
  intro u
  filter_upwards [high_enough (3^u*48000)] with k hk
  unfold count longer
  rw [Nat.add_sub_cancel_left]
  exact Nat.le_log_of_pow_le (by decide) ((Nat.le_div_iff_mul_le (by decide)).mpr
    (hk.trans (Nat.le_self_pow (by decide) _)))

theorem count_rate :
    Tendsto (fun k : ℕ => (count k:ℝ)/k) atTop (𝓝 (Real.logb 3 2)) := by
  apply optimal_rate
  filter_upwards [robust,eventually_ge_atTop (2200:ℕ)] with k h hk
  have he : Even ((2:ℕ)^k) := Even.pow_of_ne_zero (by decide) (by omega)
  have hu : (2:ℕ)^k < 2*2^k := by linarith [show 0 < (2:ℕ)^k by positivity]
  obtain ⟨_,_,_,_,p,_,hg,_⟩ := h _ le_rfl hu he _ Subset.rfl (by omega)
  exact ⟨count_lower _,2^k,p 0,le_rfl,hu,(hg 0 (by unfold rows;positivity)).2 _ le_rfl⟩

theorem forced :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, 2^k ≤ n → n < 2*2^k → Even n →
      ¬ GN53.target k n →
      ∀ B ⊆ keep k n, (keep k n).card ≤ 2*B.card →
        ∃ v ∈ admiss n (modulus k), ∃ p : ℕ → ℕ → ℕ,
          (∀ i < rows k, ∀ l < count k, Entry k n 2 v (p i l) B ∧ Fresh.Split n (p i l)) ∧
          (∀ i < rows k, Fresh.Mutual (p i) (count k) n ∧ Universal k (count k) (p i)) ∧
          Across n (rows k) (count k) p := by
  filter_upwards [robust,eventually_ge_atTop (2200:ℕ)] with k h hk n hn hu he hf B hb hh
  obtain ⟨j,hj,v,hv,p,hp,hg,ha⟩ := h n hn hu he B hb hh
  have h0 : 0 < rows k := by unfold rows; positivity
  obtain ⟨hl,hr⟩ := mem_Icc.mp hj
  rcases show j=1 ∨ j=2 by omega with rfl|rfl
  · exfalso
    apply hf
    apply row_target hk (count_lower k)
    refine ⟨p 0,?_,(hg 0 h0).2 n hn⟩
    intro i hi
    obtain ⟨_,h1,h2,_,_,h3,_,_,_,_,_,h4,_⟩ := hp 0 h0 i hi
    exact ⟨h1,h2,h3,h4 rfl⟩
  refine ⟨v,hv,p,?_,hg,ha⟩
  intro i hi l hl
  have hx := hp i hi l hl
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hs⟩ := hx
  exact ⟨hp _ hi _ hl,hs rfl⟩

#print axioms extra
#print axioms count_rate
#print axioms forced
end GN53.Slots.Joint



