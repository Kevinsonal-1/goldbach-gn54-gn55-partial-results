import Window
import Ray
namespace GN53.Slots
open Finset Packets Radial
open scoped Classical
set_option maxHeartbeats 1600000

def factor (k : ℕ) := 16384*(k+1)^4
def slots (k : ℕ) := Nat.log 3 (2^k / factor k)

theorem slots_bounds {k : ℕ} (hk : 2200 ≤ k) :
    2 ≤ slots k ∧ slots k ≤ k ∧ 3^(slots k)*factor k ≤ 2^k ∧
    2^k < 3^(slots k+1)*factor k := by
  obtain ⟨hd,_,hh,_⟩ := depth_bounds hk
  have h9 : 3^2 ≤ 2^k / factor k := by
    refine (Nat.le_div_iff_mul_le (by unfold factor; positivity)).mpr ?_
    exact (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hd)
      (Nat.mul_le_mul_left 16384 (Nat.pow_le_pow_right (by omega : 0 < k+1)
        (by decide : 4 ≤ 5)))).trans hh
  have hp : 2^k / factor k ≠ 0 := by omega
  refine ⟨Nat.le_log_of_pow_le (by decide) h9,?_,
    (Nat.le_div_iff_mul_le (by unfold factor; positivity)).mp (Nat.pow_log_le_self 3 hp),?_⟩
  · have h := Nat.log_mono_right (b:=3) ((Nat.div_le_self (2^k) (factor k)).trans
      (Nat.pow_le_pow_left (by decide : 2 ≤ 3) k))
    rwa [Nat.log_pow (by decide)] at h
  · exact (Nat.div_lt_iff_lt_mul (by unfold factor; positivity)).mp
      (Nat.lt_pow_succ_log_self (by decide) _)
theorem loss_four {k : ℕ} (hk : 2200 ≤ k) :
    Nat.log 3 (2^k) ≤ slots k + 4 * Nat.log 3 k + 13 := by
  have hk3 := Nat.lt_pow_succ_log_self (b:=3) (by decide) k
  have hden : factor k ≤ 3^(9+4*Nat.log 3 k + 4) := by
    calc
      _ ≤ 3^9*(3^(Nat.log 3 k+1))^4 :=
        Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left hk3 4)
      _ = _ := by rw [←pow_mul,←pow_add]; congr 1; omega
  have hh := (slots_bounds hk).2.2.2.trans_le (Nat.mul_le_mul_left _ hden)
  rw [←pow_add] at hh
  have hh' := Nat.log_lt_of_lt_pow (by positivity) hh
  omega


def Centered (k : ℕ) (p : ℕ → ℕ) : Prop :=
  ∃ a, 4*len k < a ∧ a ≤ 5*len k + 1 ∧
    (∑ i ∈ range (slots k), Nat.dist a (p i)) < len k ∧
    ∀ i < slots k, p i % k = a % k

-- Zero-total case adapted from Core9.subsourced. Nonzero totals use the
-- sum of the distances to a single anchor instead of a fixed window.
lemma center_gap {k d a : ℕ} {p : ℕ → ℕ} (hk : 2200 ≤ k) (hd : d ≤ k)
    (ha : 4*len k < a) (hp : ∀ i < d, p i ≤ 5*len k+1)
    (hr : ∀ i < d, p i % k = a % k)
    (hs : (∑ i ∈ range d, Nat.dist a (p i)) < len k) (hf : Affine p d) :
    Universal k d p := by
  obtain ⟨hD,hN,_⟩ := sizes hk
  have hu : 5*len k+1 ≤ 2^k := by
    have := Nat.mul_le_mul_right (len k) (show 16 ≤ 16*(k+1) by omega)
    omega
  apply close (fun i hi => (hp i hi).trans hu)
  · have hh : (∑ i ∈ range d, Nat.dist 0 (p i)) ≤ d*(5*len k+1) := by
      refine (sum_le_sum (g:=fun _ => 5*len k+1) ?_).trans (by simp)
      intro i hi
      simpa [Nat.dist] using hp i (mem_range.mp hi)
    have hw := hh.trans (Nat.mul_le_mul_right _ hd)
    linarith only [hw,hN,hD,Nat.zero_le (k*len k)]
  intro c hc he
  simp only [shift,Nat.cast_zero,sub_zero]
  let C := ∑ i ∈ range d, c i
  by_cases hz : C = 0
  · have hne : (∑ i ∈ range d, c i*(p i:ℤ)) ≠ 0 := by
      intro h
      obtain ⟨i,hi,hc'⟩ := he
      exact hc' (hf c hc hz h i hi)
    have hdiv : (k:ℤ) ∣ ∑ i ∈ range d, c i*(p i:ℤ) := by
      have h : (∑ i ∈ range d, c i*(p i:ℤ)) ≡ C*a [ZMOD (k:ℤ)] := by
        unfold C
        rw [sum_mul]
        refine Int.ModEq.sum fun i hi => Int.ModEq.mul_left _ ?_
        exact Int.natCast_modEq_iff.mpr (hr i (mem_range.mp hi))
      rw [hz,zero_mul,Int.modEq_zero_iff_dvd] at h
      exact h
    exact Int.le_of_dvd (abs_pos.mpr hne) (by
      rcases le_total 0 (∑ i ∈ range d, c i*(p i:ℤ)) with h|h
      · rwa [abs_of_nonneg h]
      · rwa [abs_of_nonpos h,dvd_neg])
  have hbig : (a:ℤ) ≤ |C*a| := by
    rw [abs_mul,Nat.abs_cast]
    exact le_mul_of_one_le_left (by positivity) (by rw [abs_eq_max_neg]; omega)
  have hsmall := bound_sub (x:=a) (p:=p) (k:=k) (b:=a) (by omega) hc
  simp only [shift,mul_sub,sum_sub_distrib,←sum_mul] at hsmall
  unfold C at hbig
  simp only [abs_eq_max_neg] at hsmall hbig ⊢
  omega

theorem strong_selects {k : ℕ} (hk : 2200 ≤ k) : Selects k (slots k) (Centered k) := by
  intro A hs ha
  obtain ⟨hlo,hhi,ht,_⟩ := slots_bounds hk
  have hD := (sizes hk).1
  have hmass : k*3^(slots k) < A.card := by
    have hn := (sizes hk).2.2.trans (Nat.mul_le_mul_left _ ha)
    by_contra! h
    have hh := (ht.trans hn).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h))
    unfold factor at hh
    have hh' : 0 < 3^(slots k)*(k+1)^3*(6784*k+16384) := by positivity
    linarith only [hh,hh']
  have hm : ∀ u ∈ A, u%k ∈ range k := fun _ _ => mem_range.mpr (Nat.mod_lt _ (by omega))
  obtain ⟨v,_,hv⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (n:=3^(slots k)) hm (by rw [card_range]; exact hmass)
  let Q := A.filter fun u => u%k = v
  have hq : InBand k Q := fun u hu => hs u (mem_filter.mp hu).1
  obtain ⟨a,ha',p,hp,hdist,hf⟩ := cluster (by omega : 0 < len k)
    (by omega : 1 ≤ slots k) hq hv.le
  have hr : ∀ i < slots k, p i % k = a % k :=
    fun i hi => (mem_filter.mp (hp i hi)).2.trans (mem_filter.mp ha').2.symm
  obtain ⟨hl,hu⟩ := hq _ ha'
  exact ⟨p,fun i hi => (mem_filter.mp (hp i hi)).1,⟨a,hl,hu,hdist,hr⟩,
    center_gap hk hhi hl (fun i hi => (hq _ (hp i hi)).2) hr hdist hf⟩
#print axioms slots_bounds
#print axioms loss_four
#print axioms strong_selects
end GN53.Slots
