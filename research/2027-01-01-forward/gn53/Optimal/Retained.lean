import Units
import Chen
namespace GN53.Slots
open Finset Packets Packets.Chen
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

-- Preserve the exact hypotheses delivered by Chen.keep. On the second
-- layer, the two factors are distinct. There is no assumption on the
-- existence of any specific layer.
def Retained (k n d : ℕ) : Prop :=
  ∃ j ∈ Icc 1 2, ∃ p : ℕ → ℕ, (∀ i < d,
    5 ≤ p i ∧ p i < 2^k/2 ∧ 4*len k < p i ∧ p i ≤ 5*len k ∧ (p i).Prime ∧
    1 < n-p i ∧ (fac n (p i)).Nodup ∧ (∀ r ∈ fac n (p i), n ≤ r^8) ∧
    (fac n (p i)).length = j ∧ ((n-p i).Prime ∨ Two n (p i))) ∧ Universal k d p

theorem retained_of_count {k n d m : ℕ} (hk : 2200 ≤ k) (hd : 1 ≤ d)
    (hu : d ≤ k) (hm : k ≤ m) (hm' : m ≤ 4*len k)
    (hc : 2*(m.totient*(3^d-1)) < (keep k n).card) : Retained k n d := by
  have hf : ∀ x ∈ keep k n, (fac n x).length ∈ Icc 1 2 := by
    intro x hx
    obtain ⟨hs,h2⟩ := mem_filter.mp hx
    have h1 := (mem_filter.mp hs).2.2.1
    exact mem_Icc.mpr ⟨List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil _).mpr h1),h2⟩
  obtain ⟨j,hj,hh⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (n:=m.totient*(3^d-1)) hf (by rw [show (Icc (1:ℕ) 2).card = 2 by decide]; exact hc)
  let A := (keep k n).filter fun x => (fac n x).length = j
  have hA (x : ℕ) (hx : x ∈ A) := mem_filter.mp (mem_filter.mp (mem_filter.mp hx).1).1
  have hb : InBand k A := by
    intro x hx
    obtain ⟨hl,hr⟩ := mem_Ioc.mp (hA _ hx).1
    exact ⟨hl,by omega⟩
  obtain ⟨_,_,p,hp,_,hg⟩ := units_select hk hd hu hm hm' hb (fun x hx => (hA x hx).2.1) hh
  refine ⟨j,hj,p,?_,hg⟩
  intro i hi
  have hx := (hp i hi).1
  obtain ⟨h5,hN⟩ := bounds hk hb hx
  obtain ⟨hs,hpr,hq,hnd,hr⟩ := hA _ hx
  obtain ⟨hl,hu'⟩ := mem_Ioc.mp hs
  obtain ⟨hk',hj'⟩ := mem_filter.mp hx
  exact ⟨h5,hN,hl,hu',hpr,hq,hnd,hr,hj',or_iff_not_imp_left.mpr (split_keep hk')⟩

def baseTwo (k : ℕ) := slots k - 7

lemma base_range {k : ℕ} (hk : 2200 ≤ k) :
    1 ≤ baseTwo k ∧ baseTwo k ≤ k ∧ 3^(baseTwo k)*2187 = 3^(slots k) := by
  have h8 : 8 ≤ slots k := by
    obtain ⟨_,ha,hb⟩ := arithmetic hk
    have h := (Nat.mul_le_mul_left (16*(k+1))
      (Nat.mul_le_mul_left 4 (scale_bounds k).1.le)).trans
        ((Nat.mul_le_mul_left (16*(k+1)) ha).trans hb)
    apply Nat.le_log_of_pow_le (by decide)
    apply (Nat.le_div_iff_mul_le (by unfold factor; positivity)).mpr
    unfold scale at h
    unfold factor
    have ht := Nat.mul_le_mul_left (8192*(k+1)^5)
      (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 10 ≤ k/3-2))
    linarith only [h,ht,Nat.zero_le ((k+1)^4),Nat.zero_le (k*(k+1)^4)]
  have := (slots_bounds hk).2.1
  unfold baseTwo
  refine ⟨by omega,by omega,?_⟩
  rw [show (2187:ℕ)=3^7 by decide,←pow_add,Nat.sub_add_cancel (by omega)]

theorem retained_base {k n : ℕ} (hk : 2200 ≤ k)
    (hc : len k ≤ 128000*(k+1)^2*(keep k n).card) : Retained k n (baseTwo k) := by
  obtain ⟨hd,hu,he⟩ := base_range hk
  obtain ⟨hD,_,hN⟩ := sizes hk
  apply retained_of_count hk hd hu le_rfl (by omega)
  have ht := ((slots_bounds hk).2.2.1.trans hN).trans (Nat.mul_le_mul_left _ hc)
  rw [←he] at ht
  unfold factor at ht
  by_contra! h
  have h' := h.trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul (Nat.totient_le k)
    (Nat.sub_le _ _)))
  have hh := ht.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h'))
  have hz : 0 < 3^(baseTwo k)*(k+1)^3*(19447808*k+35831808) := by positivity
  linarith only [hh,hz]

#print axioms retained_of_count
#print axioms retained_base
end
end GN53.Slots
