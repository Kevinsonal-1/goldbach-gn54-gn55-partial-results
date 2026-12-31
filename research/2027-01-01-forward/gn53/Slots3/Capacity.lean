import Limit
namespace GN53.Slots
open Filter Finset Packets
open scoped Classical Topology
noncomputable section

-- Arbitrary restrictions on the slots in addition to the actual n-circle test.
abbrev Rule := ℕ → (ℕ → ℕ) → Prop
def feasible (k n : ℕ) (R : Rule) (d : ℕ) := ∃ p, R d p ∧ Gap k n d p
def menu (k n : ℕ) (R : Rule) := (range (k+1)).filter (feasible k n R)
def capacity (k n : ℕ) (R : Rule) := (insert 0 (menu k n R)).max' (by simp)

lemma is_max {k n : ℕ} {R : Rule} (hk : 2200 ≤ k) (hn : 2^k ≤ n) (hn' : n < 2*2^k)
    (hs : feasible k n R (slots k)) :
    slots k ≤ capacity k n R ∧ feasible k n R (capacity k n R) ∧
    (∀ d, feasible k n R d → d ≤ capacity k n R) ∧
    k * 3^(capacity k n R) ≤ n := by
  have hk' := (Nat.lt_two_pow_self (n:=k)).le.trans hn
  have hupper (d : ℕ) (h : feasible k n R d) : d ≤ capacity k n R := by
    obtain ⟨p,hp,hg⟩ := h
    have hc := packing (by omega) hk' hg
    have hh := (Nat.mul_le_mul_right (3^d) (show 2 ≤ k by omega)).trans hc
    have hle : d ≤ k := by
      by_contra! he
      have hu := (Nat.pow_le_pow_left (by decide : 2 ≤ 3) k).trans
        (Nat.pow_le_pow_right (by decide : 0 < 3) he.le)
      omega
    apply le_max'
    exact mem_insert_of_mem (mem_filter.mpr ⟨mem_range.mpr (by omega),p,hp,hg⟩)
  have hl := hupper _ hs
  have hp := (slots_bounds hk).1
  have hmem : capacity k n R ∈ insert 0 (menu k n R) := max'_mem _ _
  have hm := (mem_insert.mp hmem).resolve_left (by omega)
  have hf := (mem_filter.mp hm).2
  obtain ⟨p,_,hg⟩ := hf
  exact ⟨hl,(mem_filter.mp hm).2,hupper,packing (by omega) hk' hg⟩

theorem capacity_rate {n : ℕ → ℕ} {R : ℕ → Rule}
    (h : ∀ᶠ k : ℕ in atTop, 2^k ≤ n k ∧ n k < 2*2^k ∧ feasible k (n k) (R k) (slots k)) :
    Tendsto (fun k => (capacity k (n k) (R k):ℝ)/k) atTop (𝓝 (Real.logb 3 2)) := by
  apply optimal_rate
  filter_upwards [h,eventually_ge_atTop (2200:ℕ)] with k hs hk
  obtain ⟨hn,hn',hfeas⟩ := hs
  obtain ⟨hl,⟨p,_,hg⟩,_⟩ := is_max hk hn hn' hfeas
  exact ⟨hl,n k,p,hn,hn',hg⟩

theorem slots_rate :
    Tendsto (fun k : ℕ => (slots k:ℝ)/k) atTop (𝓝 (Real.logb 3 2)) := by
  apply optimal_rate
  filter_upwards [eventually_ge_atTop (2200:ℕ)] with k hk
  let A := Ioc (4*len k) (5*len k)
  have hb : InBand k A := by
    intro x hx
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hx
    exact ⟨hl,by omega⟩
  have hm : len k ≤ 150*(k+1)^2*A.card := by
    have he : A.card = len k := by unfold A; rw [Nat.card_Ioc]; omega
    rw [he]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  obtain ⟨p,_,_,hg⟩ := strong_selects hk A hb hm
  exact ⟨le_rfl,2^k,p,le_rfl,by linarith [show 0 < (2:ℕ)^k by positivity],hg _ le_rfl⟩
#print axioms is_max
#print axioms capacity_rate
#print axioms slots_rate
end
end GN53.Slots

