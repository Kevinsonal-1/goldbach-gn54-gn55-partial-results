import TripleSupply
import Core9
namespace GN53.Packets.Three
open Finset Filter
open Barycenter.BV.Dynamic.Rich (P3 supply)
open scoped Classical
noncomputable section
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1800000

def sieveLevel (k : ℕ) := 2^(10*k/222)

lemma large_scale {k : ℕ} (hk : 30000 ≤ k) :
    (sieveLevel k)^221 ≤ (len k)^10 ∧ (2*2^k)^10 ≤ (sieveLevel k)^223 := by
  let a := k/222
  have ha : 100 ≤ a := by unfold a; omega
  have ht := (step_bounds k).2
  have hs : 32*step k ≤ 2^a := by
    have h₁ := growth (a:=a-5) (by omega)
    have h₂ : 2^a = 2^(a-5)*32 := by
      rw [show (32:ℕ) = 2^5 by decide,← pow_add,show a-5+5=a by omega]
    unfold a at *
    omega
  constructor
  · have h0 : 0 < step k := by have := (step_bounds k).1; omega
    have hh : 2^(k-a) ≤ len k := by
      apply (Nat.le_div_iff_mul_le (by positivity : 0 < 32*step k)).mpr
      calc
        _ ≤ 2^(k-a) * 2^a := Nat.mul_le_mul_left _ hs
        _ ≤ 2^k := by rw [← pow_add, Nat.sub_add_cancel (by unfold a; omega : a ≤ k)]
        _ ≤ XL k := by unfold XL; omega
    refine le_trans ?_ (Nat.pow_le_pow_left hh 10)
    unfold sieveLevel
    rw [←pow_mul,←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by unfold a; omega)
  · unfold sieveLevel
    rw [←pow_succ',←pow_mul,←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)

def pool (k n i : ℕ) :=
  (Ico (tile k i) (tile k i+width k)).filter (P3 n (sieveLevel k))
def rich (k n : ℕ) :=
  (range (bins k)).filter fun i => 3*limit k < (pool k n i).card

lemma long_supply :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, 2^k ≤ n → n < 2*2^k → Even n →
      ∃ A : Finset ℕ, (∀ p ∈ A, 4*len k < p ∧ p ≤ 5*len k ∧ P3 n (sieveLevel k) p) ∧
        len k ≤ 30*(k+1)^2*A.card := by
  obtain ⟨Z,hZ⟩ := eventually_atTop.mp supply
  filter_upwards [eventually_ge_atTop (30000:ℕ),eventually_ge_atTop (222*Z)] with k hk hz n hn hu he
  have hZ' : Z ≤ sieveLevel k := le_trans (show Z ≤ 10*k/222 by omega) (Nat.lt_two_pow_self).le
  obtain ⟨hs,hx⟩ := large_scale hk
  obtain ⟨_,_,hi⟩ := arithmetic (show 2200 ≤ k by omega)
  have h₀ : 0 < len k := lt_of_lt_of_le (by unfold sieveLevel; positivity)
    (Barycenter.BV.Dynamic.Rich.near (by unfold sieveLevel; exact Nat.one_le_pow _ _ (by decide)) hs)
  have h₁ : 16*len k ≤ 2^k := (Nat.mul_le_mul_right (len k) (show 16 ≤ 16*(k+1) by omega)).trans hi
  obtain ⟨A,hA,hc⟩ := hZ _ hZ' (4*len k) (5*len k) n
    (hs.trans (Nat.pow_le_pow_left (show len k ≤ 4*len k by omega) 10))
    (by omega) (by omega) (by omega) ((Nat.pow_lt_pow_left hu (by decide : 10≠0)).trans_le hx) he
  refine ⟨A,hA,?_⟩
  have hz' : Real.log (sieveLevel k) ≤ (7/10)*((k:ℝ)+1)/22 := by
    unfold sieveLevel
    rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
    have h₃ : ((10*k/222:ℕ):ℝ)*22 ≤ k := by exact_mod_cast (show (10*k/222)*22≤k by omega)
    nlinarith [Real.log_two_lt_d9,Nat.cast_nonneg (α:=ℝ) (10*k/222)]
  have hv : Real.log ((5*len k:ℕ):ℝ) ≤ (7/10)*((k:ℝ)+1) := by
    refine (Real.log_le_log (by positivity : (0:ℝ)<((5*len k:ℕ):ℝ))
      (by exact_mod_cast (show 5*len k ≤ 2^k by omega) : ((5*len k:ℕ):ℝ) ≤ 2^k)).trans ?_
    rw [Real.log_pow]
    nlinarith [Real.log_two_lt_d9,Nat.cast_nonneg (α:=ℝ) k]
  have hv' : 0 ≤ Real.log ((5*len k:ℕ):ℝ) := Real.log_nonneg
    (by exact_mod_cast (show 1 ≤ 5*len k by omega))
  have hcap : 1320*Real.log (sieveLevel k)*Real.log ((5*len k:ℕ):ℝ) ≤ 30*((k:ℝ)+1)^2 := by
    rw [mul_assoc]
    have hh := mul_le_mul hz' hv hv' (by positivity)
    linarith [sq_nonneg ((k:ℝ)+1)]
  have h₄ := hc.trans (mul_le_mul_of_nonneg_right hcap (Nat.cast_nonneg _))
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat] at h₄
  have hh : (len k:ℝ) ≤ 30*((k:ℝ)+1)^2*A.card := by linarith
  exact_mod_cast hh

#print axioms long_supply


lemma allocate {k n p : ℕ} (hk : 2200 ≤ k)
    (hp : 4*len k < p ∧ p ≤ 5*len k ∧ P3 n (sieveLevel k) p) :
    slot k p ∈ range (bins k) ∧ p ∈ pool k n (slot k p) := by
  obtain ⟨hl,hu,hpr⟩ := hp
  have h0 : 0 < width k := lt_of_lt_of_le (by omega) (width_info hk).1
  have hi : slot k p < bins k :=
    Nat.lt_succ_of_le (Nat.div_le_div_right (show p-baseL k ≤ len k by unfold baseL; omega))
  have hp1 : tile k (slot k p) ≤ p := by
    have := Nat.div_mul_le_self (p-baseL k) (width k)
    unfold tile slot baseL at *
    omega
  have hp2 : p < tile k (slot k p) + width k := by
    have := Nat.lt_mul_div_succ (p-baseL k) h0
    rw [mul_add,mul_one,mul_comm (width k)] at this
    unfold tile slot baseL at *
    omega
  exact ⟨mem_range.mpr hi,mem_filter.mpr ⟨mem_Ico.mpr ⟨hp1,hp2⟩,hpr⟩⟩

lemma grouped {k n : ℕ} {A : Finset ℕ} (hk : 2200 ≤ k)
    (hA : ∀ p ∈ A, 4*len k < p ∧ p ≤ 5*len k ∧ P3 n (sieveLevel k) p) :
    A.card ≤ bins k*(3*limit k) + (rich k n).card*width k := by
  have hm : Set.MapsTo (slot k) (A : Set ℕ) (range (bins k) : Set ℕ) :=
    fun _ hp => (allocate hk (hA _ hp)).1
  have hj : rich k n ⊆ range (bins k) := filter_subset _ _
  rw [card_eq_sum_card_fiberwise hm]
  have hh : ∀ i ∈ range (bins k),
      (A.filter fun p => slot k p = i).card ≤
        3*limit k + if i ∈ rich k n then width k else 0 := by
    intro i hi
    have hsub : A.filter (fun p => slot k p = i) ⊆
        pool k n i := by
      intro p hp
      obtain ⟨hp,he⟩ := mem_filter.mp hp
      rw [←he]
      exact (allocate hk (hA _ hp)).2
    refine (card_le_card hsub).trans ?_
    split
    · have hb : pool k n i ⊆ Ico (tile k i) (tile k i+width k) :=
        filter_subset _ _
      exact le_add_left ((card_le_card hb).trans_eq (by simp [Nat.card_Ico]))
    · rename_i hf
      rw [add_zero]
      exact le_of_not_gt (fun h => hf (mem_filter.mpr ⟨hi,h⟩))
  refine (sum_le_sum hh).trans ?_
  rw [sum_add_distrib,←sum_filter,show (range (bins k)).filter (fun i => i ∈ rich k n) =
      rich k n by
    ext i
    exact mem_filter.trans (and_iff_right_of_imp (fun h => hj h))]
  simp

theorem many_windows :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, 2^k ≤ n → n < 2*2^k → Even n →
      len k < 512*(rich k n).card*width k*(k+1)^2 := by
  filter_upwards [long_supply,eventually_ge_atTop (2200:ℕ)] with k hs hk n hn hu he
  obtain ⟨A,hA,hmass⟩ := hs n hn hu he
  have h0 := grouped hk hA
  obtain ⟨ht,hw,_⟩ := arithmetic hk
  have h1 : width k ≤ lower k := Nat.div_le_self _ _
  have h2 : bins k*width k ≤ len k+width k := by
    unfold bins
    rw [add_mul,one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  have h3 := Nat.mul_le_mul_right ((k+1)^2) h0
  have h4 := Nat.mul_le_mul_left (bins k) ht
  have h5 : 0 < len k := by have := (width_info hk).1; omega
  have h6 := (width_info hk).2.1
  have h7 := Nat.mul_le_mul_right (width k) (show 4≤k+1 by omega)
  linarith only [hmass,h3,h4,h2,h6,h7,hw,h5]

def order (n p : ℕ) := (n-p).primeFactorsList.length
def layer (k n t i : ℕ) := (pool k n i).filter fun p => order n p = t
def cells (k n t : ℕ) := (rich k n).filter fun i => limit k < (layer k n t i).card

lemma one_layer {k n i : ℕ} (hi : i ∈ rich k n) :
    ∃ t ∈ Icc 1 3, i ∈ cells k n t := by
  have hmap : ∀ p ∈ pool k n i, order n p ∈ Icc 1 3 := by
    intro p hp
    obtain ⟨_,_,h,_,hl⟩ := mem_filter.mp hp
    refine mem_Icc.mpr ⟨?_,hl⟩
    unfold order
    exact List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil _).mpr h)
  have hbig := (mem_filter.mp hi).2
  obtain ⟨t,ht,hh⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (n:=limit k) hmap (by rw [show (Icc (1:ℕ) 3).card = 3 by decide]; exact hbig)
  exact ⟨t,ht,mem_filter.mpr ⟨hi,hh⟩⟩

lemma common_layer (k n : ℕ) :
    ∃ t ∈ Icc 1 3, (rich k n).card ≤ 3*(cells k n t).card := by
  have hsub : rich k n ⊆ (Icc 1 3).biUnion (cells k n) := by
    intro i hi
    exact mem_biUnion.mpr (one_layer hi)
  have hs := (card_le_card hsub).trans (card_biUnion_le)
  obtain ⟨t,ht,hmax⟩ := exists_max_image (Icc 1 3) (fun t => (cells k n t).card)
    (show (Icc (1:ℕ) 3).Nonempty from ⟨1,by decide⟩)
  refine ⟨t,ht,hs.trans ((sum_le_sum hmax).trans ?_)⟩
  simp

def Selected (k n t i : ℕ) (p : ℕ → ℕ) : Prop :=
  (∀ j < k/3, tile k i ≤ p j ∧ p j < tile k i + width k ∧
    5 ≤ p j ∧ p j < 2^k/2 ∧ P3 n (sieveLevel k) (p j) ∧ order n (p j) = t) ∧
  ∀ r ≥ 2^k, FullGap k r p

lemma select {k n t i : ℕ} (hk : 2200 ≤ k) (hi : i ∈ cells k n t) :
    FitsWindow k (tile k i) ∧ 3*limit k < (trial k n (tile k i) (sieveLevel k)).card ∧
    limit k < (layer k n t i).card ∧ ∃ p, Selected k n t i p := by
  obtain ⟨hi,hsize⟩ := mem_filter.mp hi
  obtain ⟨hi,hcard⟩ := mem_filter.mp hi
  obtain ⟨hf,hlo,hhi⟩ := tile_geometry hk (mem_range.mp hi)
  have hsub : pool k n i ⊆ trial k n (tile k i) (sieveLevel k) := by
    intro p hp
    obtain ⟨h,hp,_,hr,_⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨h,hp,hr⟩
  have hs : ∀ p∈layer k n t i, tile k i ≤ p ∧ p < tile k i + width k :=
    fun _ hp => mem_Ico.mp (mem_filter.mp (mem_filter.mp hp).1).1
  obtain ⟨p,hp,hgap⟩ := span_gap hk hf hs hsize
  refine ⟨hf,hcard.trans_le (card_le_card hsub),hsize,p,?_,hgap⟩
  intro j hj
  obtain ⟨hl,hu⟩ := hs _ (hp _ hj)
  obtain ⟨h,ht⟩ := mem_filter.mp (hp _ hj)
  exact ⟨hl,hu,by omega,by omega,(mem_filter.mp h).2,ht⟩

theorem pointwise_three :
    ∃ K : ℕ, 30000 ≤ K ∧ ∀ k ≥ K, ∀ n : ℕ, 2^k ≤ n → n < 2*2^k → Even n →
      ∃ t ∈ Icc 1 3, (cells k n t).Nonempty ∧
        len k < 1536*(cells k n t).card*width k*(k+1)^2 ∧
        ∀ i ∈ cells k n t, FitsWindow k (tile k i) ∧
          3*limit k < (trial k n (tile k i) (sieveLevel k)).card ∧
          limit k < (layer k n t i).card ∧ ∃ p, Selected k n t i p := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp many_windows
  refine ⟨max 30000 K,le_max_left _ _,?_⟩
  intro k hk n hn hu he
  obtain ⟨t,ht,h⟩ := common_layer k n
  have hc := hK k (by omega) n hn hu he
  have hcnt : len k < 1536*(cells k n t).card*width k*(k+1)^2 := by
    refine hc.trans_le ?_
    have h0 := Nat.mul_le_mul_left 512 h
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  have hne : (cells k n t).Nonempty := by
    by_contra h'
    rw [not_nonempty_iff_eq_empty.mp h',card_empty,mul_zero,zero_mul,zero_mul] at hcnt
    omega
  exact ⟨t,ht,hne,hcnt,fun _ hi => select (by omega) hi⟩

#print axioms many_windows
#print axioms pointwise_three
end
end GN53.Packets.Three
