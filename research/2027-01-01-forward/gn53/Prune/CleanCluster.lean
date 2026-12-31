import Refresh
import Tree11
namespace GN53.Slots
open Finset Packets Radial
open scoped Classical
set_option maxHeartbeats 2100000

theorem clean_cluster {Q : Finset ℕ} {k n z d : ℕ} (hk : 2200≤k)
    (hu : n<2*2^k) (hz : 4*k<z) (hd : 1≤d) (hdk : d≤k)
    (hb : InBand k Q) (clean : ∀ y∈Q, Fresh.clean n z y)
    (hc : 3^d + waste k n z ≤ Q.card) :
    ∃ a ∈ Q, ∃ p : ℕ → ℕ, (∀ i < d, p i ∈ Q) ∧ Fresh.Mutual p d n ∧
      2*(∑ i ∈ range d, Nat.dist a (p i))+k ≤ 4*len k ∧ Affine p d := by
  obtain ⟨B,hbq,hc',hr⟩ := prune hk hb hu hz
  have hD : 0<len k := by have := (sizes hk).1; omega
  obtain ⟨a,ha,hh⟩ := anchor (Q:=B) (D:=len k) (d:=d)
    (fun x hx => hb x (hbq hx)) (by omega)
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  obtain ⟨f,v,hf,hv,hs⟩ := grow hD hh t (by omega)
  obtain ⟨p,hp',hcop⟩ := refresh (p:=f) (v:=v) (by omega : 3 ≤ z) clean (hbq ha)
    (by omega : t<k) (fun i hi => (hf i hi).2) hv (fun i hi => hr _ (hf i hi).1 _)
  have hp (i : ℕ) (hi : i<t) : p i ∈ Q ∧ Level (shift a (p i)) (v i) :=
    ⟨(mem_filter.mp (hp' i hi).1).1,room_level (hf i hi).2 (hp' i hi).1⟩
  have hmove : k*(∑ i∈range t, Nat.dist a (p i)) ≤
      k*(∑ i∈range t, Nat.dist a (f i)) + t*len k := by
    rw [mul_sum,mul_sum,show t*len k = ∑ _i∈range t, len k by simp,←sum_add_distrib]
    refine sum_le_sum ?_
    intro i hi
    have hi' := mem_range.mp hi
    have hcell : cell (len k) k (p i) = cell (len k) k (f i) :=
      congrArg Prod.fst (mem_filter.mp (hp' i hi').1).2
    have hdist := diameter (hb _ (hp i hi').1).1 (hb _ (hbq (hf i hi').1)).1 hcell
    have ht : Nat.dist a (p i) ≤ Nat.dist a (f i) + Nat.dist (p i) (f i) := by
      unfold Nat.dist
      omega
    exact (Nat.mul_le_mul_left k ht).trans (by rw [Nat.mul_add]; omega)
  have hsquare : k^2 ≤ len k := by
    have h1 : k+1 ≤ 2^(k/100) := by have := growth (a:=k/100) (by omega); omega
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 64*(k+1))
    refine le_trans ?_ (sizes hk).2.2
    refine le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left 64 h1)
      (Nat.pow_le_pow_left (show k ≤ 2^(k/100) by omega) 2)) ?_
    rw [show (64:ℕ)=2^6 by decide,←pow_mul,←pow_add,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hsum : 2*(∑ i∈range t, Nat.dist a (p i))+k ≤ 4*len k := by
    rw [show t.succ-t=1 by omega,pow_one] at hs
    apply le_of_mul_le_mul_left _ (by omega : 0<k)
    have h₁ := Nat.mul_lt_mul_of_pos_left
      (show (∑ i ∈ range t, Nat.dist a (f i)) < len k by omega) (by omega : 0<k)
    linarith only [hmove,h₁,hsquare,Nat.mul_le_mul_right (len k) hdk,Nat.zero_le (len k)]
  let q := Function.update p t a
  have hq' (i : ℕ) (hi : i < t) : q i = p i := Function.update_of_ne hi.ne _ _
  have hqa : q t = a := Function.update_self _ _ _
  refine ⟨a,hbq ha,q,?_,?_,?_,?_⟩
  · intro i hi
    by_cases h : i=t
    · rw [h,hqa]; exact hbq ha
    · rw [hq' i (by omega)]
      exact (hp i (by omega)).1
  · intro i hi j hj hij
    have hi' : i<t := by omega
    rw [hq' _ hi']
    by_cases he : j=t
    · rw [he,hqa]
      exact (hp' i hi').2.symm
    rw [hq' j (by omega)]
    exact hcop i hi' j (by omega) hij.ne
  · rw [sum_range_succ,hqa,Nat.dist_self,add_zero]
    have he : (∑ i ∈ range t, Nat.dist a (q i)) = ∑ i ∈ range t, Nat.dist a (p i) := by
      refine sum_congr rfl fun i hi => ?_
      rw [hq' i (mem_range.mp hi)]
    rw [he]
    exact hsum
  intro c hcoef hsum hw
  have hz : (∑ i ∈ range (t+1), c i * shift a (q i)) = 0 := by
    simp only [shift,mul_sub,sum_sub_distrib,←sum_mul,hsum,hw,zero_mul,sub_zero]
  rw [sum_range_succ,hqa,show shift a a = 0 by simp [shift],mul_zero,add_zero] at hz
  have hzero (i : ℕ) (hi : i < t) : c i = 0 := by
    by_contra hne
    refine unique_level (r:=fun l => shift a (q l)) (v:=v) ?_ hv
      (fun j hj => hcoef j (by omega)) ⟨i,hi,hne⟩ hz
    intro j hj
    rw [hq' j hj]
    exact (hp j hj).2
  rw [sum_range_succ,sum_eq_zero (fun i hi => hzero i (mem_range.mp hi))] at hsum
  intro i hi
  by_cases he : i=t
  · subst i; simpa using hsum
  exact hzero i (by omega)

lemma wide_gap {k d a m : ℕ} (hm : k ≤ m) {p : ℕ → ℕ} (hk : 2200 ≤ k) (hd : d ≤ k)
    (ha : 4*len k < a) (hp : ∀ i < d, p i ≤ 5*len k+1)
    (hr : ∀ i < d, p i % m = a % m)
    (hs : 2*(∑ i ∈ range d, Nat.dist a (p i))+k ≤ 4*len k) (hf : Affine p d) :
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
    have hdiv : (m:ℤ) ∣ ∑ i ∈ range d, c i*(p i:ℤ) := by
      have h : (∑ i ∈ range d, c i*(p i:ℤ)) ≡ C*a [ZMOD (m:ℤ)] := by
        unfold C
        rw [sum_mul]
        refine Int.ModEq.sum fun i hi => Int.ModEq.mul_left _ ?_
        exact Int.natCast_modEq_iff.mpr (hr i (mem_range.mp hi))
      rw [hz,zero_mul,Int.modEq_zero_iff_dvd] at h
      exact h
    refine le_trans (show (k:ℤ) ≤ m by exact_mod_cast hm) ?_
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



#print axioms clean_cluster
#print axioms wide_gap
end GN53.Slots

