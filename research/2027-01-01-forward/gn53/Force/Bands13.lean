import Pressure13
namespace GN53.Sweep
open Real Finset Filter GN53.Packets GN53.Packets.Slice.Front GN53.ChenGrid
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {k n z a b : ℕ}

def label (n a : ℕ) := (levelBin n a / 3072,decide a.Prime)
def bins := (Icc 1 7) ×ˢ (univ : Finset Bool)
def liftF (k n z a : ℕ) := flow k n a - (26/100*main k n z)*(1/(a:ℝ))
def hot (k n z : ℕ) (c : ℕ × Bool) :=
  (cof n).filter fun a => label n a=c ∧ 0 < liftF k n z a

lemma root_lower (ha : a∈cof n) : n≤a^8 := by
  have hh := (mem_filter.mp ha).2
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hh.pos.ne'
  have ht := hh.pos
  exact (hh.rough p (Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩)).trans
    (Nat.pow_le_pow_left (Nat.le_of_dvd (by omega) hd) _)

lemma flip_semiprime (hn : 0<log n) (ha : a∈cof n) (hp : a.Prime)
    (hb : b∈columns k n a) : b∈cof n ∧ b.Prime ∧ a∈columns k n b := by
  have hlt := (mem_filter.mp hb).2.1
  have hpr := (Nat.mem_primesLE.mp (mem_filter.mp hb).1).2
  have h₁ := (forward ha hb).1
  have h₂ : a∈(n-(n-a*b)).primeFactors := by
    rw [Nat.sub_sub_self hlt.le]
    exact Nat.mem_primeFactors.mpr ⟨hp,dvd_mul_right a b,Nat.mul_ne_zero hp.ne_zero hpr.ne_zero⟩
  obtain ⟨hr,hs,_⟩ := reverse hn h₁ h₂
  rw [Nat.sub_sub_self hlt.le,Nat.mul_div_cancel_left _ hp.pos] at hr hs
  exact ⟨hr,hpr,hs⟩

lemma locate (hn : 0<log n) (hm : 0 < main k n z)
    (hs : 18/1000*main k n z < ∑ a∈cof n,liftF k n z a) :
    ∃ c∈bins, main k n z/800 < ∑ a∈hot k n z c,liftF k n z a := by
  have h (x : ℕ) (hx : x∈cof n) : label n x ∈ bins := by
    have hh := (mem_filter.mp hx).2
    have h₀ := lower_index hn hh.pos.le (root_lower hx)
    have h₁ := hh.idx
    exact mem_product.mpr ⟨mem_Icc.mpr (by unfold label;dsimp;omega),mem_univ _⟩
  rw [←sum_fiberwise_of_maps_to h] at hs
  by_contra! hf
  have he : bins.card=14 := by simp [bins,Nat.card_Icc]
  have hx (c) (hc : c∈bins) :
      ∑ a∈(cof n).filter (fun a => label n a=c),liftF k n z a ≤ main k n z/800 := by
    refine le_trans ?_ (hf c hc)
    apply sum_le_sum_of_subset_of_nonpos
    · intro x h'
      obtain ⟨h₁,h₂,_⟩ := mem_filter.mp h'
      exact mem_filter.mpr ⟨h₁,h₂⟩
    intro x hx hx'
    exact le_of_not_gt fun hp => hx' (mem_filter.mpr
      ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2,hp⟩)
  have hi := hs.trans_le (sum_le_sum hx)
  rw [sum_const,he,nsmul_eq_mul] at hi
  norm_num at hi
  linarith

#print axioms root_lower
#print axioms flip_semiprime
#print axioms locate
end
end GN53.Sweep
