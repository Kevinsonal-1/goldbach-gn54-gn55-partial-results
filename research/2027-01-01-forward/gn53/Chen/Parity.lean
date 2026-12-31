import Chen

namespace GN53.Packets.Chen
open Finset ArithmeticFunction
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000

/-- A coarser partition for this particular interval. -/
theorem coarse {k n : ℕ} (hk : 2200 ≤ k) (hn : 2^k ≤ n)
    (hc : k * limit k < (exacts k n).card) : target k n := by
  have hd := (arithmetic hk).2.1
  have hu := (arithmetic hk).2.2
  have hw := (width_info hk).1
  have hw' : width k ≤ lower k := Nat.div_le_self _ _
  have hkD : k+1 ≤ len k := by omega
  let W := len k / k + 1
  have hW : 0 < W := Nat.succ_pos _
  have h₁ : len k < k*W := Nat.lt_mul_div_succ _ (by omega)
  have h₂ : k*W ≤ len k + k := by
    unfold W
    rw [mul_add,mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
  let f := fun p : ℕ => (p-(4*len k+1))/W
  have info (p : ℕ) (hp : p ∈ exacts k n) :
      4*len k < p ∧ p ≤ 5*len k ∧ p ∈ pairs k n := by
    obtain ⟨hm,hq⟩ := mem_filter.mp hp
    obtain ⟨hi,hp',_⟩ := mem_filter.mp (mem_filter.mp hm).1
    obtain ⟨hl,hg⟩ := mem_Ioc.mp hi
    have h₃ := Nat.le_mul_of_pos_left (len k) (show 0 < k+1 by omega)
    rw [mul_assoc] at hu
    exact ⟨hl,hg,mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,hp',hq⟩⟩
  have hm : ∀ p ∈ exacts k n, f p ∈ range k := by
    intro p hp
    have := info p hp
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hW).mpr (by omega))
  obtain ⟨i,hi,hh⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to (n:=limit k)
    hm (by rw [card_range]; exact hc)
  let L := 4*len k+1 + i*W
  have hi' := Nat.mul_le_mul_right W (mem_range.mp hi : i+1 ≤ k)
  rw [Nat.succ_mul] at hi'
  have hlo : 2*(k/3)*W+k ≤ L := by
    have := Nat.mul_le_mul_right W (show 2*(k/3) ≤ k by omega)
    unfold L
    omega
  have hup : k + 2*(k/3)*(L+W) ≤ 2^k := by
    have hl : L+W ≤ 7*len k := by unfold L; omega
    have hm' := Nat.mul_le_mul (show 2*(k/3) ≤ k+1 by omega) hl
    linarith only [hkD,hm',hu,show 0 ≤ k*len k by positivity]
  have hs (p : ℕ) (hp : p ∈ (exacts k n).filter (fun x => f x = i)) :
      0+L ≤ p ∧ p < 0+L+W := by
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    have hl := (info p hp).1
    have h₃ : f p * W ≤ p-(4*len k+1) := Nat.div_mul_le_self _ _
    have h₄ : p-(4*len k+1) < W*(f p+1) := Nat.lt_mul_div_succ _ hW
    rw [he,mul_add,mul_one,mul_comm W] at h₄
    rw [he] at h₃
    unfold L
    omega
  obtain ⟨p,hp,hb,hsep⟩ := subsourced (x:=0) (by omega : 0 < k)
    (by omega : 2 ≤ k/3) hlo hup hs hh
  exact Radial.zero hn hn ⟨p,fun j hj => (info _ (mem_filter.mp (hp j hj)).1).2.2,
    by omega,hsep⟩

def bias (k n : ℕ) : ℤ := ∑ p ∈ keep k n, moebius (n-p)

theorem parity_identity (k n : ℕ) :
    bias k n + 2*(exacts k n).card = ((keep k n).card : ℤ) := by
  have h (p : ℕ) (hp : p ∈ keep k n) :
      moebius (n-p) + (if (n-p).Prime then (2:ℤ) else 0) = 1 := by
    by_cases hq : (n-p).Prime
    · rw [ite_eq_left hq,moebius_apply_prime hq]
      norm_num
    rw [ite_eq_right hq]
    obtain ⟨a,b,ha,hb,_,hab,he⟩ := split_keep hp hq
    rw [he,isMultiplicative_moebius.map_mul_of_coprime
      ((Nat.coprime_primes ha hb).mpr hab.ne),moebius_apply_prime ha,moebius_apply_prime hb]
    norm_num
  have hh := sum_congr (s₁:=keep k n) rfl h
  rw [sum_add_distrib,←sum_filter] at hh
  simpa [bias,exacts,mul_comm] using hh

theorem parity_obstruction {k n : ℕ} (hk : 2200 ≤ k) (hn : 2^k ≤ n)
    (hf : ¬target k n) :
    ((keep k n).card : ℤ) ≤ bias k n + 2*k*limit k := by
  have h : (exacts k n).card ≤ k*limit k := le_of_not_gt fun hh => hf (coarse hk hn hh)
  have hc : ((exacts k n).card:ℤ) ≤ (k:ℤ)*limit k := by exact_mod_cast h
  linarith only [hc,parity_identity k n]

theorem parity_suffices {k n : ℕ} (hk : 2200 ≤ k) (hn : 2^k ≤ n)
    (hb : Budget k n)
    (hm : (7:ℤ)*((k:ℤ)+1)^2*(bias k n + 2*k*limit k) < len k) : target k n := by
  by_contra hf
  have h : (len k:ℤ) ≤ 7*((k:ℤ)+1)^2*(keep k n).card := by exact_mod_cast supply hb
  exact hm.not_ge (h.trans (mul_le_mul_of_nonneg_left (parity_obstruction hk hn hf)
    (by positivity)))

#print axioms coarse
#print axioms parity_identity
#print axioms parity_obstruction
#print axioms parity_suffices
end
end GN53.Packets.Chen
