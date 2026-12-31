-- GN53 adaptation of the project's selection-1229/barycenter/Pointwise14.lean.
-- BV theorem imported from lixiang90/AnalyticNumberTheory-Lean as migrated by
-- the same project, Apache 2.0, see LICENSE and README.md.
-- Changes: one excluded class per modulus, sharper induction, levels and penalty count.
import Mathlib
import AnalyticNumberTheory.PrimeDistribution.BombieriVinogradov


-- Threshold

namespace Barycenter

def Mid (n p : ℕ) : Prop := n ≤ 4*p ∧ 4*p ≤ 3*n

def Pair (n p : ℕ) : Prop := p < n ∧ Nat.Prime p ∧ Nat.Prime (n-p)

def Child (n e p : ℕ) : Prop :=
  let m := 2*n + 2*e
  ∃ q r, Pair m q ∧ Pair m r ∧ q ≠ r ∧ Mid m q ∧ Nat.dist (q+r) (4*p+2*e) ≤ 6

def Claim : Prop :=
  ∀ n : ℕ, 262144 ≤ n → Even n → ∀ e : ℕ, e ≤ 1 →
    ∀ p : ℕ, Pair n p → Mid n p → Child n e p

lemma pair_flip {n p : ℕ} (h : Pair n p) : Pair n (n-p) := by
  obtain ⟨hl, hp, hn⟩ := h
  have := hp.two_le
  exact ⟨by omega, hn, by rwa [Nat.sub_sub_self hl.le]⟩

lemma mid_flip {n p : ℕ} (h : Mid n p) : Mid n (n-p) := by
  unfold Mid at *
  omega

lemma child_flip {n p e : ℕ} (hp : p ≤ n) (h : Child n e p) : Child n e (n-p) := by
  obtain ⟨q,r,hq,hr,hne,hc,hd⟩ := h
  refine ⟨_,_,pair_flip hq,pair_flip hr,?_,mid_flip hc,?_⟩
  · have := hq.1
    have := hr.1
    omega
  · have hq' := hq.1
    have hr' := hr.1
    unfold Nat.dist at *
    omega

lemma reduce_half : Claim ↔
    ∀ n : ℕ, 262144 ≤ n → Even n → ∀ e : ℕ, e ≤ 1 →
      ∀ p : ℕ, Pair n p → Mid n p → 2*p ≤ n → Child n e p := by
  constructor
  · exact fun h n hn he e he' p hp hm _ => h n hn he e he' p hp hm
  intro h n hn he e he' p hp hm
  by_cases hle : 2*p ≤ n
  · exact h n hn he e he' p hp hm hle
  have h' := child_flip (Nat.sub_le n p) (h n hn he e he' _ (pair_flip hp) (mid_flip hm) (by omega))
  rwa [Nat.sub_sub_self hp.1.le] at h'

lemma pair_odd {m q : ℕ} (hm : 6 ≤ m) (he : Even m) (hq : Pair m q) :
    q % 2 = 1 := by
  rw [Nat.even_iff] at he
  rcases hq.2.1.eq_two_or_odd with h | h
  · rcases hq.2.2.eq_two_or_odd with h' | h' <;> omega
  exact h

lemma shifts {n e p q r : ℕ} (hn : 262144 ≤ n)
    (hq : Pair (2*n+2*e) q) (hr : Pair (2*n+2*e) r) :
    Nat.dist (q+r) (4*p+2*e) ≤ 6 ↔
    ∃ j : ℕ, j ≤ 6 ∧ q+r+6 = 4*p+2*e+2*j := by
  have he : Even (2*n+2*e) := Nat.even_iff.mpr (by omega)
  have := pair_odd (by omega) he hq
  have := pair_odd (by omega) he hr
  unfold Nat.dist
  constructor
  · intro h
    exact ⟨(q+r+6-(4*p+2*e))/2, by omega, by omega⟩
  · rintro ⟨j,hj,h⟩
    omega

def Central (n : ℕ) : Prop := ∃ p, Pair n p ∧ Mid n p

theorem descent (h : Claim)
    (base : ∀ n : ℕ, 262144 ≤ n → n < 524288 → Even n → Central n) :
    ∀ n : ℕ, 262144 ≤ n → Even n → Central n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn he
    by_cases small : n < 524288
    · exact base n hn small he
    have hev := Nat.even_iff.mp he
    let a := 2*(n/4)
    let e := n/2%2
    have ae : Even a := Nat.even_iff.mpr (by unfold a; omega)
    have an : 262144 ≤ a := by unfold a; omega
    obtain ⟨p,hp,hc⟩ := ih a (by unfold a; omega) an ae
    obtain ⟨q,_,hq,_,_,hm,_⟩ := h a an ae e (by unfold e; omega) p hp hc
    have eq : n = 2*a+2*e := by unfold a e; omega
    rw [eq]
    exact ⟨q,hq,hm⟩



def Avoid (a b l x : ℕ) : Prop :=
  a % l ≠ x % l ∧ b % l ≠ x % l ∧ (a+x) % l ≠ 0 ∧ (b+x) % l ≠ 0

lemma avoidLarge (a b l : ℕ) (hl : 5 ≤ l) : ∃ x, Avoid a b l x := by
  let bad : Finset ℕ := {a % l, b % l, (l-a%l)%l, (l-b%l)%l}
  have bound : bad.card < (Finset.range l).card := by
    rw [Finset.card_range]
    unfold bad
    have h₁ := Finset.card_insert_le (a%l) ({b%l,(l-a%l)%l,(l-b%l)%l} : Finset ℕ)
    have h₂ := Finset.card_insert_le (b%l) ({(l-a%l)%l,(l-b%l)%l} : Finset ℕ)
    have h₃ := Finset.card_insert_le ((l-a%l)%l) ({(l-b%l)%l} : Finset ℕ)
    rw [Finset.card_singleton] at h₃
    omega
  obtain ⟨x,hx,good⟩ := Finset.exists_mem_notMem_of_card_lt_card bound
  rw [Finset.mem_range] at hx
  simp only [bad, Finset.mem_insert, Finset.mem_singleton, not_or] at good
  have neg (c : ℕ) (hc : x ≠ (l-c%l)%l) : (c+x)%l ≠ 0 := by
    intro hz
    have h : c+x ≡ c+(l-c%l) [MOD l] := by
      have hh : c+(l-c%l) ≡ 0 [MOD l] := by
        have hle := Nat.mod_lt c (by omega : 0 < l)
        have h' := (Nat.mod_modEq c l).add (Nat.ModEq.refl (l-c%l))
        rw [Nat.add_sub_of_le hle.le] at h'
        exact h'.symm.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _))
      exact (show c+x ≡ 0 [MOD l] from hz.trans (Nat.zero_mod _).symm).trans hh.symm
    have hh := Nat.ModEq.add_left_cancel (Nat.ModEq.refl c) h
    exact hc ((Nat.mod_eq_of_lt hx).symm.trans hh)
  exact ⟨x, by rw [Nat.mod_eq_of_lt hx]; exact Ne.symm good.1,
    by rw [Nat.mod_eq_of_lt hx]; exact Ne.symm good.2.1,
    neg a good.2.2.1, neg b good.2.2.2⟩

lemma local_solution {a b l : ℕ} (h2 : a%2=b%2) (h3 : a%3=b%3)
    (hl : Nat.Prime l) : ∃ x, Avoid a b l x := by
  by_cases h : l = 2
  · subst l
    by_cases h' : a%2 = 0
    · exact ⟨1, by unfold Avoid; omega⟩
    · exact ⟨0, by unfold Avoid; omega⟩
  by_cases h' : l = 3
  · subst l
    by_cases h'' : a%3 = 0
    · exact ⟨1, by unfold Avoid; omega⟩
    · exact ⟨0, by unfold Avoid; omega⟩
  have := hl.two_le
  have hf : l ≠ 4 := by intro hf; subst l; norm_num at hl
  exact avoidLarge a b l (by omega)

lemma crt_offset {a b : ℕ} (h2 : a%2=b%2) (h3 : a%3=b%3)
    (S : Finset ℕ) (hs : ∀ l ∈ S, Nat.Prime l) :
    ∃ x : ℕ, (∏ l ∈ S, l) ≤ x ∧ x < 2*(∏ l ∈ S, l) ∧ ∀ l ∈ S, Avoid a b l x := by
  have loc : ∀ l : ℕ, ∃ x, l ∈ S → Avoid a b l x := by
    intro l
    by_cases h : l ∈ S
    · obtain ⟨x,hx⟩ := local_solution h2 h3 (hs l h)
      exact ⟨x,fun _ => hx⟩
    exact ⟨0,fun h' => (h h').elim⟩
  choose v hv using loc
  have nz : ∀ l ∈ S, id l ≠ 0 := fun l hl => (hs l hl).ne_zero
  have pp : Set.Pairwise (↑S : Set ℕ) (Function.onFun Nat.Coprime id) :=
    fun i hi j hj hij => (Nat.coprime_primes (hs i hi) (hs j hj)).mpr hij
  let y := Nat.chineseRemainderOfFinset v id S nz pp
  let w := ∏ l ∈ S, l
  have hy : (y : ℕ) < w := Nat.chineseRemainderOfFinset_lt_prod v id nz pp
  refine ⟨y.val+w, Nat.le_add_left _ _, by change y.val+w < 2*w; omega, ?_⟩
  intro l hl
  have hw : l ∣ w := Finset.dvd_prod_of_mem id hl
  have eq : y.val+w ≡ v l [MOD l] := by
    simpa using (show y.val ≡ v l [MOD l] from y.property l hl).add
      (Nat.modEq_zero_iff_dvd.mpr hw)
  have ha := (Nat.ModEq.refl a).add eq
  have hb := (Nat.ModEq.refl b).add eq
  unfold Nat.ModEq at ha hb eq
  unfold Avoid
  rw [ha,hb,eq]
  exact hv l hl

def Rough (S : Finset ℕ) (u : ℕ) : Prop := 1 < u ∧ ∀ l ∈ S, ¬ l ∣ u

lemma rough_sub {a x : ℕ} {S : Finset ℕ} (h : x+1 < a)
    (hx : ∀ l ∈ S, a%l ≠ x%l) : Rough S (a-x) := by
  refine ⟨by omega, ?_⟩
  intro l hl hd
  have eq := (Nat.modEq_zero_iff_dvd.mpr hd).add (Nat.ModEq.refl x)
  rw [Nat.sub_add_cancel (by omega),zero_add] at eq
  exact hx l hl eq

lemma rough_add {a x : ℕ} {S : Finset ℕ} (h : x+1 < a)
    (hx : ∀ l ∈ S, (a+x)%l ≠ 0) : Rough S (a+x) :=
  ⟨by omega, fun l hl hd => hx l hl (Nat.mod_eq_zero_of_dvd hd)⟩

def SievedChild (S : Finset ℕ) (n e p : ℕ) : Prop :=
  let m := 2*n+2*e
  ∃ q r : ℕ, q < m ∧ r < m ∧ q ≠ r ∧ Mid m q ∧ Nat.dist (q+r) (4*p+2*e) ≤ 2 ∧
    Rough S q ∧ Rough S (m-q) ∧ Rough S r ∧ Rough S (m-r)

theorem sieve {n e p : ℕ} (hn : 262144 ≤ n) (hm : Mid n p)
    (S : Finset ℕ) (hs : ∀ l ∈ S, Nat.Prime l) (hw : 4*(∏ l ∈ S, l)+4 ≤ n) :
    SievedChild S n e p := by
  unfold Mid at hm
  let m := 2*n+2*e
  let a := 2*p+e+1-((2*p+e+1+m)%3)
  let b := m-a
  have ha : 2*p+e ≤ a+1 ∧ a ≤ 2*p+e+1 := by unfold a; omega
  have hab : a+b=m := by unfold b m; omega
  have h2 : a%2=b%2 := by unfold m at hab; omega
  have h3 : a%3=b%3 := by unfold a at hab ⊢; omega
  obtain ⟨x,hx,hx',good⟩ := crt_offset h2 h3 S hs
  have hx0 : 0 < x := by omega
  have ha' : x+1 < a := by omega
  have hb' : x+1 < b := by unfold m at hab; omega
  have ap := rough_add (S := S) ha' (fun l hl => (good l hl).2.2.1)
  have bp := rough_add (S := S) hb' (fun l hl => (good l hl).2.2.2)
  have am := rough_sub (S := S) ha' (fun l hl => (good l hl).1)
  have bm := rough_sub (S := S) hb' (fun l hl => (good l hl).2.1)
  unfold m at hab
  have eqp : 2*n+2*e-(a+x) = b-x := by omega
  have eqm : 2*n+2*e-(a-x) = b+x := by omega
  by_cases hab' : a ≤ b
  · exact ⟨a+x,a-x,by omega,by omega,by omega,by unfold Mid; omega,
      by unfold Nat.dist; omega, ap, by rwa [eqp], am, by rwa [eqm]⟩
  · exact ⟨a-x,a+x,by omega,by omega,by omega,by unfold Mid; omega,
      by unfold Nat.dist; omega, am, by rwa [eqm], ap, by rwa [eqp]⟩


end Barycenter
namespace Barycenter.Sifting
open Finset
set_option maxHeartbeats 1300000

def Pool (N d r : ℕ) (B : ℕ → Finset ℕ) (S : Finset ℕ) : Finset ℕ :=
  (range N).filter (fun x => x ≡ r [MOD d] ∧ ∀ l ∈ S, x%l ∉ B l)

def join (d l r b : ℕ) (co : d.Coprime l) : ℕ :=
  (Nat.chineseRemainder co r b).val

lemma subpool {N d r l b : ℕ} (co : d.Coprime l) (hb : b < l)
    (B : ℕ → Finset ℕ) (S : Finset ℕ) :
    (Pool N d r B S).filter (fun x => x%l = b) =
      Pool N (d*l) (join d l r b co) B S := by
  ext x
  have hd : join d l r b co ≡ r [MOD d] := (Nat.chineseRemainder co r b).property.1
  have hl : join d l r b co ≡ b [MOD l] := (Nat.chineseRemainder co r b).property.2
  simp only [Pool,mem_filter,← Nat.modEq_and_modEq_iff_modEq_mul co]
  have hl' : join d l r b co % l = b := Eq.trans hl (Nat.mod_eq_of_lt hb)
  unfold Nat.ModEq at hd ⊢
  rw [hd,hl']
  tauto

lemma split_pool (N d r l : ℕ) (co : d.Coprime l) (B : ℕ → Finset ℕ)
    (hb : ∀ b ∈ B l, b < l) (S : Finset ℕ) :
    (Pool N d r B (insert l S)).card +
      ∑ b ∈ B l, (Pool N (d*l) (join d l r b co) B S).card = (Pool N d r B S).card := by
  have eq : Pool N d r B (insert l S) =
      (Pool N d r B S).filter (fun x => x%l ∉ B l) := by
    ext x
    simp only [Pool,mem_filter,forall_mem_insert]
    tauto
  rw [eq,add_comm]
  have ef : (∑ b ∈ B l, (Pool N (d*l) (join d l r b co) B S).card) =
      ((Pool N d r B S).filter (fun x => x%l ∈ B l)).card := by
    rw [← sum_card_fiberwise_eq_card_filter _ (B l) (fun x => x%l)]
    exact sum_congr rfl fun b hb' => congrArg card (subpool co (hb b hb') B S).symm
  rw [ef]
  exact card_filter_add_card_filter_not _

def mainTerm (N d : ℕ) (B : ℕ → Finset ℕ) (S : Finset ℕ) : ℚ :=
  (N : ℚ)/d * ∏ l ∈ S, (1 - ((B l).card : ℚ)/l)

def budget (B : ℕ → Finset ℕ) (S : Finset ℕ) : ℚ :=
  ∏ l ∈ S, (1 + ((B l).card : ℚ))

lemma base_error (N d r : ℕ) (hd : 0 < d) (B : ℕ → Finset ℕ) :
    |((Pool N d r B ∅).card : ℚ) - (N : ℚ)/d| ≤ 1 := by
  have eq : Pool N d r B ∅ = (range N).filter (fun x => x ≡ r [MOD d]) := by
    ext; simp [Pool]
  rw [eq,← Nat.count_eq_card_filter_range,Nat.count_modEq_card N hd r]
  have hd' : (0 : ℚ) < d := by exact_mod_cast hd
  have h₁ : ((N/d : ℕ) : ℚ) ≤ (N : ℚ)/d := by
    rw [le_div_iff₀ hd',mul_comm]
    exact_mod_cast Nat.mul_div_le N d
  have h₂ : (N : ℚ)/d < ((N/d : ℕ) : ℚ)+1 := by
    rw [div_lt_iff₀ hd',mul_comm]
    exact_mod_cast Nat.lt_mul_div_succ N hd
  rw [abs_le]
  split <;> push_cast <;> constructor <;> linarith


end Barycenter.Sifting
namespace Barycenter.Sifting
open Finset
set_option maxHeartbeats 1500000
abbrev err (B : ℕ → Finset ℕ) (S : Finset ℕ) (N d r : ℕ) : ℚ :=
  ((Pool N d r B S).card : ℚ) - mainTerm N d B S

def Ok (B : ℕ → Finset ℕ) (S : Finset ℕ) : Prop :=
  ∀ l ∈ S, Nat.Prime l ∧ (∀ b ∈ B l, b < l) ∧ (B l).card < l

def Controlled (B : ℕ → Finset ℕ) (S : Finset ℕ) (C L : ℕ) : Prop :=
  ∀ k N d r : ℕ, 0 < d → (∀ l ∈ S, d.Coprime l) → d*C*L^k ≤ N →
  (4:ℚ)^k ≤ mainTerm N d B S ∧ (4:ℚ)^k * |err B S N d r| ≤ mainTerm N d B S

lemma control_empty (B : ℕ → Finset ℕ) : Controlled B ∅ 1 4 := by
  intro k N d r hd _ hN
  have h : (4:ℚ)^k ≤ (N:ℚ)/d := by
    rw [le_div_iff₀ (by exact_mod_cast hd : (0:ℚ) < d),mul_comm]
    exact_mod_cast (show d*4^k ≤ N by simpa using hN)
  simp only [mainTerm,prod_empty,mul_one,err]
  refine ⟨h,?_⟩
  exact (mul_le_of_le_one_right (by positivity) (base_error N d r hd B)).trans h

lemma control_mono {B : ℕ → Finset ℕ} {S : Finset ℕ} {C L C' L' : ℕ}
    (h : Controlled B S C L) (hC : C ≤ C') (hL : L ≤ L') : Controlled B S C' L' := by
  intro k N d r hd co hn
  apply h k N d r hd co
  exact le_trans (by gcongr) hn



end Barycenter.Sifting
namespace Barycenter.Sifting
open Finset Real
set_option maxHeartbeats 1500000

lemma log_progress {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    (b-a)/(b*log b) ≤ log (log b) - log (log a) := by
  have ha' : 0 < a := by linarith
  have hb' : 0 < b := by linarith
  have hla := log_pos ha
  have hlb := log_pos (ha.trans_le hab)
  have h₁ := Real.log_le_sub_one_of_pos (div_pos ha' hb')
  have h₂ := Real.log_le_sub_one_of_pos (div_pos hla hlb)
  rw [Real.log_div ha'.ne' hb'.ne'] at h₁
  rw [Real.log_div hla.ne' hlb.ne'] at h₂
  rw [show (b-a)/(b*log b)=(b-a)/b/log b by ring]
  have h₃ : (b-a)/b ≤ log b-log a := by
    rw [sub_div,div_self hb'.ne']
    linarith
  apply (div_le_div_of_nonneg_right h₃ hlb.le).trans
  rw [sub_div,div_self hlb.ne']
  linarith

noncomputable def allowance (a b mass : ℝ) : ℝ :=
  log 4 * (1/log a + log (log b) - log (log a)) +
    (mass-log 4*b)/(b*log b)

lemma advance {a b c mass : ℝ} (hb : 1 < b) (hbc : b ≤ c) (hm : mass ≤ log 4*b) :
    allowance a b mass ≤ allowance a c mass := by
  have hb' : 0 < b := by linarith
  have hc' : 0 < c := by linarith
  have hlb := log_pos hb
  have hl := Real.log_le_log hb' hbc
  have h₁ : (mass-log 4*b)/(b*log b) ≤ (mass-log 4*b)/(c*log c) := by
    rw [div_le_div_iff₀ (by positivity) (by have := log_pos (hb.trans_le hbc); positivity)]
    exact mul_le_mul_of_nonpos_left (mul_le_mul hbc hl hlb.le hc'.le) (sub_nonpos.mpr hm)
  have h₂ := mul_le_mul_of_nonneg_left (log_progress hb hbc) (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4))
  unfold allowance
  rw [← mul_div_assoc] at h₂
  rw [show (mass-log 4*c)/(c*log c) =
    (mass-log 4*b)/(c*log c) - log 4*(c-b)/(c*log c) by ring]
  linarith

lemma theta_bound (T : Finset ℕ) {b : ℝ} (hb : 0 ≤ b)
    (hs : ∀ l ∈ T, Nat.Prime l) (hu : ∀ l ∈ T, (l:ℝ) ≤ b) :
    ∑ l ∈ T, log (l:ℝ) ≤ log 4*b := by
  apply le_trans _ (Chebyshev.theta_le_log4_mul_x hb)
  rw [Chebyshev.theta_eq_sum_primesLE]
  apply sum_le_sum_of_subset_of_nonneg
  · intro l hl
    exact Nat.mem_primesLE.mpr ⟨Nat.le_floor (hu l hl),hs l hl⟩
  · intro l hl _
    exact log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hl).2.one_lt.le)

lemma abel (T : Finset ℕ) {a b : ℝ} (ha : 1 < a) (hab : a ≤ b)
    (hs : ∀ l ∈ T, Nat.Prime l) (hl : ∀ l ∈ T, a ≤ (l:ℝ)) (hu : ∀ l ∈ T, (l:ℝ) ≤ b) :
    ∑ l ∈ T, (1:ℝ)/l ≤ allowance a b (∑ l ∈ T, log (l:ℝ)) := by
  induction T using Finset.induction_on_max generalizing b with
  | empty =>
    simp only [sum_empty]
    refine le_trans ?_ (advance ha hab (show 0 ≤ log 4*a from
      mul_nonneg (log_nonneg (by norm_num)) (by linarith)))
    have := log_pos ha
    have : 0 < a := by linarith
    unfold allowance
    field_simp
    linarith
  | insert l T hlt ih =>
    have hn : l ∉ T := fun h => (lt_irrefl _) (hlt l h)
    have h₁ := hl l (mem_insert_self _ _)
    have h₂ := hu l (mem_insert_self _ _)
    have h₃ := ha.trans_le h₁
    have h₄ : ∀ i ∈ insert l T, (i:ℝ) ≤ l := by
      intro i hi
      rcases mem_insert.mp hi with rfl|h
      · exact le_rfl
      exact_mod_cast (hlt i h).le
    specialize ih h₁ (fun i hi => hs i (mem_insert_of_mem hi))
      (fun i hi => hl i (mem_insert_of_mem hi)) (fun i hi => h₄ i (mem_insert_of_mem hi))
    refine le_trans ?_ (advance h₃ h₂ (theta_bound _ (by linarith) hs h₄))
    rw [sum_insert hn,sum_insert hn]
    have h₅ : 0 < (l:ℝ) := by linarith
    have h₆ := log_pos h₃
    refine le_trans (add_le_add_right ih _) ?_
    unfold allowance
    apply le_of_eq
    field_simp
    ring

lemma high_harmonic {N : ℕ} (hN : 64 < N) (T : Finset ℕ)
    (hs : ∀ l ∈ T, Nat.Prime l) (hlo : ∀ l ∈ T, N.sqrt < l) (hhi : ∀ l ∈ T, l ≤ N)
    (h64 : ∀ l ∈ T, 64 < l) :
    ∑ l ∈ T, (1:ℚ)/l ≤ 13/10 := by
  let a := max 64 (Real.sqrt N)
  have hn : (64:ℝ) < N := by exact_mod_cast hN
  have ha : 64 ≤ a := le_max_left _ _
  have ha' : 1 < a := by linarith
  have han : a ≤ N := max_le hn.le (Real.sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩)
  have ht := abel T ha' han hs (fun l h => max_le (by exact_mod_cast (h64 l h).le)
    (Real.sqrt_le_iff.mpr ⟨by positivity,by rw [sq]; exact_mod_cast (Nat.sqrt_lt.mp (hlo l h)).le⟩))
    (fun l h => by exact_mod_cast hhi l h)
  have hm := theta_bound T (show (0:ℝ) ≤ N by positivity) hs (fun l h => by exact_mod_cast hhi l h)
  have he : log (log (N:ℝ)) - log (log a) ≤ log 2 := by
    have h₁ : (N:ℝ) ≤ a^2 := by
      have hh : Real.sqrt N ≤ a := le_max_right _ _
      exact (Real.sqrt_le_iff.mp hh).2
    have h₂ := Real.log_le_log (by linarith) h₁
    rw [Real.log_pow] at h₂
    norm_num at h₂
    have hal := Real.log_pos ha'
    have h₃ := Real.log_le_log (log_pos (by linarith : 1 < (N:ℝ))) h₂
    rw [Real.log_mul (by norm_num) hal.ne'] at h₃
    linarith
  have hlg : 0 ≤ log 4 := log_nonneg (by norm_num)
  have h₀ : (0:ℝ) < log a := log_pos ha'
  have hu : log 4*(1/log a) ≤ 1/3 := by
    have h₁ := Real.log_le_log (by norm_num : (0:ℝ)<4^3) (by norm_num; exact ha : (4:ℝ)^3 ≤ a)
    rw [Real.log_pow] at h₁
    rw [← mul_div_assoc,mul_one,div_le_iff₀ h₀]
    norm_num at h₁
    linarith
  have hln : 0 < log (N:ℝ) := log_pos (by linarith)
  have hneg := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hm)
    (show (0:ℝ) ≤ N * log (N:ℝ) by positivity)
  have sq : log 4 * log 2 ≤ 29/30 := by
    rw [show (4:ℝ)=2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    nlinarith [Real.log_two_lt_d9, Real.log_two_gt_d9]
  rw [← Rat.cast_le (K := ℝ)]
  push_cast
  unfold allowance at ht
  linarith [mul_le_mul_of_nonneg_left he hlg]

end Barycenter.Sifting

namespace Barycenter.Sifting
open Finset
set_option maxHeartbeats 1300000

lemma err_insert {B : ℕ → Finset ℕ} {S : Finset ℕ} {N d r l k : ℕ}
    (hl : l ∉ S) (co : d.Coprime l) (hb : ∀ b ∈ B l, b < l)
    (R : ℚ) (bound : ∀ b : ℕ, (4:ℚ)^k * |err B S N (d*l) (join d l r b co)| ≤ R) :
    (4:ℚ)^(k+1) * |err B (insert l S) N d r| ≤
    (4:ℚ)^(k+1) * |err B S N d r| + 4*((B l).card : ℚ)*R := by
  let e := fun b => err B S N (d*l) (join d l r b co)
  have diff : mainTerm N d B S - mainTerm N d B (insert l S) =
      ((B l).card : ℚ) * mainTerm N (d*l) B S := by
    unfold mainTerm
    rw [prod_insert hl]
    push_cast
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  have eq : err B (insert l S) N d r = err B S N d r - ∑ b ∈ B l, e b := by
    have step' := congrArg (Nat.cast : ℕ → ℚ) (split_pool N d r l co B hb S)
    push_cast at step'
    unfold e err
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← step']
    linarith
  have es : (4:ℚ)^k * |∑ b ∈ B l, e b| ≤ ((B l).card : ℚ) * R := by
    refine le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)) ?_
    rw [Finset.mul_sum]
    simpa [e] using sum_le_sum (s:=B l) (fun b _ => bound b)
  rw [eq,pow_succ]
  have h := mul_le_mul_of_nonneg_left (abs_sub (err B S N d r) (∑ b ∈ B l, e b))
    (by positivity : 0 ≤ (4:ℚ)^k * 4)
  linarith

def amp (B : ℕ → Finset ℕ) (T : Finset ℕ) : ℚ :=
  ∏ l ∈ T, (1 + 4*((B l).card : ℚ)/l)
def dens (B : ℕ → Finset ℕ) (T : Finset ℕ) : ℚ :=
  ∏ l ∈ T, (1 - ((B l).card : ℚ)/l)

lemma amp_ge (B : ℕ → Finset ℕ) (T : Finset ℕ) : 1 ≤ amp B T := by
  unfold amp
  exact one_le_prod₀ (by intro i hi; exact le_add_of_nonneg_right (by positivity))

lemma dens_bounds {B : ℕ → Finset ℕ} {T : Finset ℕ} (ok : Ok B T) :
    0 ≤ dens B T ∧ dens B T ≤ 1 := by
  have h (l : ℕ) (hl : l ∈ T) : 0 ≤ 1 - ((B l).card : ℚ)/l := by
    have hp := ok l hl
    rw [sub_nonneg,div_le_iff₀ (by exact_mod_cast hp.1.pos : (0:ℚ)<l),one_mul]
    exact_mod_cast hp.2.2.le
  exact ⟨prod_nonneg h,prod_le_one₀ h (by intro i hi; exact sub_le_self _ (by positivity))⟩

lemma fast_error {B : ℕ → Finset ℕ} {S T : Finset ℕ} {C L W : ℕ}
    (ctrl : Controlled B S C L) (ok : Ok B (S ∪ T)) (dis : Disjoint S T)
    (w : 0 < W) (large : 1 ≤ L) (bound : ∀ l ∈ T, l ≤ W)
    (N d r k : ℕ) (hd : 0 < d) (co : ∀ l ∈ S ∪ T, d.Coprime l)
    (hn : d*C*(L*W)^k ≤ N) :
    (4:ℚ)^k * |err B (S ∪ T) N d r| ≤ 2*mainTerm N d B S * amp B T := by
  induction T using Finset.induction_on generalizing k d r with
  | empty =>
    simp only [union_empty] at *
    have ln : L ≤ L*W := by simpa using Nat.mul_le_mul_left L (show 1 ≤ W from w)
    have h := ctrl k N d r hd co (le_trans (by gcongr) hn)
    simp only [amp,prod_empty,mul_one]
    linarith [abs_nonneg (err B S N d r),show 0 ≤ (4:ℚ)^k by positivity]
  | @insert l T hl ih =>
    have sub : S ∪ T ⊆ S ∪ insert l T := union_subset_union (Subset.refl _) (subset_insert _ _)
    have hp := ok l (mem_union_right _ (mem_insert_self _ _))
    have co' : ∀ i ∈ S ∪ T, d.Coprime i := fun i hi => co i (sub hi)
    have cp := co l (mem_union_right _ (mem_insert_self _ _))
    have nmem : l ∉ S ∪ T := by
      exact fun h => (mem_union.mp h).elim
        (fun hs => disjoint_left.mp dis hs (mem_insert_self _ _)) hl
    specialize ih (fun i hi => ok i (sub hi)) (Disjoint.mono_right (subset_insert _ _) dis)
      (fun i hi => bound i (mem_insert_of_mem hi))
    cases k with
    | zero =>
      have hc : ∀ i ∈ S, d.Coprime i := fun i hi => co i (mem_union_left _ hi)
      obtain ⟨hm,he⟩ := ctrl 0 N d r hd hc (by simpa using hn)
      have card : (Pool N d r B (S ∪ insert l T)).card ≤ (Pool N d r B S).card := by
        apply card_le_card
        intro x hx
        obtain ⟨hx,hm,hf⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨hx,hm,fun l hl => hf l (mem_union_left _ hl)⟩
      have hcard : ((Pool N d r B (S ∪ insert l T)).card : ℚ) ≤ (Pool N d r B S).card :=
        by exact_mod_cast card
      have hdens := dens_bounds (B:=B) (T:=insert l T) (fun i hi => ok i (mem_union_right _ hi))
      have main : mainTerm N d B (S ∪ insert l T) =
          mainTerm N d B S * dens B (insert l T) := by
        unfold mainTerm dens
        rw [prod_union dis,mul_assoc]
      simp only [pow_zero,one_mul,err] at he hm ⊢
      have h₀ : 0 ≤ mainTerm N d B S := by linarith
      have hlower : 0 ≤ mainTerm N d B (S ∪ insert l T) := main.symm ▸ mul_nonneg h₀ hdens.1
      have hupper : mainTerm N d B (S ∪ insert l T) ≤ mainTerm N d B S := by
        rw [main]; exact mul_le_of_le_one_right h₀ hdens.2
      have hge := le_mul_of_one_le_right (show 0 ≤ 2 * mainTerm N d B S by linarith)
        (amp_ge B (insert l T))
      rw [abs_le]
      constructor
      · linarith [Nat.cast_nonneg (α:=ℚ) (Pool N d r B (S ∪ insert l T)).card]
      · linarith [(le_abs_self (((Pool N d r B S).card:ℚ)-mainTerm N d B S))]
    | succ k =>
      have co'' : ∀ i ∈ S ∪ T, (d*l).Coprime i := by
        intro i hi
        exact Nat.coprime_mul_iff_left.mpr ⟨co' i hi,
          (Nat.coprime_primes hp.1 (ok i (sub hi)).1).mpr (by rintro rfl; contradiction)⟩
      have hn' : d*l*C*(L*W)^k ≤ N := by
        have le : l ≤ L*W := (bound l (mem_insert_self _ _)).trans
          (by simpa using Nat.mul_le_mul_right W large)
        calc
          _ ≤ d*(L*W)*C*(L*W)^k := by gcongr
          _ = d*C*(L*W)^(k+1) := by ring
          _ ≤ N := hn
      have e₁ := ih d r (k+1) hd co' hn
      rw [union_insert]
      refine (err_insert (r:=r) (k:=k) (N:=N) nmem cp hp.2.1
        (2*mainTerm N (d*l) B S * amp B T)
        (fun b => ih (d*l) _ k (mul_pos hd hp.1.pos) co'' hn')).trans ?_
      apply le_trans (add_le_add_left e₁ _)
      unfold mainTerm amp
      rw [prod_insert hl]
      push_cast
      simp only [div_eq_mul_inv,mul_inv_rev]
      exact le_of_eq (by ring)


lemma cost {B : ℕ → Finset ℕ} {T : Finset ℕ} {K : ℕ}
    (tiny : ∀ l ∈ T, ((B l).card : ℚ)/l ≤ 1/16)
    (weight : 15/2*(∑ l ∈ T, ((B l).card : ℚ)/l) + 1 ≤ 2*(K:ℚ)) :
    2 * amp B T ≤ 4^K * dens B T := by
  let f (i : ℕ) := ((B i).card : ℝ)/i
  have hf i : 0 ≤ f i := by unfold f; positivity
  have hs i (hi : i ∈ T) : f i ≤ 1/16 := by
    have := tiny i hi
    rw [← Rat.cast_le (K:=ℝ)] at this
    push_cast at this
    exact this
  have hstep (i : ℕ) (hi : i ∈ T) :
      1+4*f i ≤ Real.exp (5*f i) * (1-f i) := by
    have h := hs i hi
    have h₀ := hf i
    have e := Real.add_one_le_exp (5/2*f i)
    have h₂ : (1+5/2*f i)^2 ≤ Real.exp (5*f i) := by
      rw [show 5*f i = 5/2*f i + 5/2*f i by ring,Real.exp_add, sq, add_comm 1]
      exact mul_self_le_mul_self (by linarith) e
    have h₃ := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ 1-f i by linarith)
    nlinarith [mul_nonneg (sq_nonneg (f i)) (show 0 ≤ 1-5*f i by linarith)]
  have hprod := prod_le_prod₀ (s:=T) (fun i _ => by have := hf i; linarith) hstep
  rw [prod_mul_distrib,← Real.exp_sum,← mul_sum] at hprod
  have hlog : 2*Real.exp (5*∑ i ∈ T,f i) ≤ (4:ℝ)^K := by
    have hw : 15/2*(∑ i ∈ T,f i)+1 ≤ 2*(K:ℝ) := by
      rw [← Rat.cast_le (K:=ℝ)] at weight
      push_cast at weight
      exact weight
    have ht : 0 ≤ ∑ i ∈ T, f i := sum_nonneg (fun i _ => hf i)
    have hl : 2/3 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hn : (1:ℝ) ≤ 2*K := by linarith
    rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_mul (by norm_num)
      (Real.exp_pos _).ne',Real.log_exp,Real.log_pow,show Real.log 4 = 2*Real.log 2 by rw [show (4:ℝ)=2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]; ring]
    nlinarith
  have hd : 0 ≤ ∏ i ∈ T, (1-f i) := prod_nonneg (fun i hi => by linarith [hs i hi])
  have result : 2*(∏ i ∈ T, (1+4*f i)) ≤ (4:ℝ)^K * ∏ i ∈ T, (1-f i) := by
    refine le_trans (mul_le_mul_of_nonneg_left hprod (by norm_num : (0:ℝ) ≤ 2)) ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hlog hd
  rw [← Rat.cast_le (K:=ℝ)]
  unfold amp dens
  push_cast
  simpa only [f,← mul_div_assoc] using result

theorem fast_block {B : ℕ → Finset ℕ} {S T : Finset ℕ} {C L W K : ℕ}
    (ctrl : Controlled B S C L) (ok : Ok B (S ∪ T)) (dis : Disjoint S T)
    (w : 0 < W) (large : 1 ≤ L) (bound : ∀ l ∈ T, l ≤ W)
    (hc : 2 * amp B T ≤ 4^K * dens B T) :
    Controlled B (S ∪ T) (C*(L*W)^K) (L*W) := by
  intro k N d r hd co hn
  have hn' : d*C*(L*W)^(k+K) ≤ N := by
    rw [pow_add]
    apply le_trans _ hn
    exact le_of_eq (by ring)
  have he := fast_error ctrl ok dis w large bound N d r (k+K) hd co hn'
  have hm := (ctrl (k+K) N d r hd (fun i hi => co i (mem_union_left _ hi)) (by
    have : L ≤ L*W := by simpa using Nat.mul_le_mul_left L (show 1 ≤ W from w)
    exact le_trans (by gcongr) hn')).1
  have main : mainTerm N d B (S ∪ T) = mainTerm N d B S * dens B T := by
    unfold mainTerm dens; rw [prod_union dis,mul_assoc]
  have hdens := (dens_bounds (B:=B) (T:=T) (fun i hi => ok i (mem_union_right _ hi))).1
  have hc' : 1 ≤ 4^K * dens B T := by linarith [amp_ge B T]
  have hpos : 0 ≤ mainTerm N d B S := le_trans (by positivity) hm
  rw [main]
  constructor
  · calc
      _ ≤ (4:ℚ)^k * (4^K * dens B T) := le_mul_of_one_le_right (by positivity) hc'
      _ = (4:ℚ)^(k+K) * dens B T := by rw [pow_add,mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right hm hdens
  · apply le_of_mul_le_mul_left _ (show (0:ℚ)<4^K by positivity)
    rw [pow_add] at he
    have h := mul_le_mul_of_nonneg_left hc hpos
    linarith


theorem discrepancy (N : ℕ) (B : ℕ → Finset ℕ) (S : Finset ℕ)
    (hs : ∀ l ∈ S, Nat.Prime l) (hb : ∀ l ∈ S, ∀ b ∈ B l, b < l)
    (d r : ℕ) (hd : 0 < d) (hc : ∀ l ∈ S, d.Coprime l) :
    |((Pool N d r B S).card : ℚ) - mainTerm N d B S| ≤ budget B S := by
  induction S using Finset.induction_on generalizing d r with
  | empty => simpa [mainTerm,budget] using base_error N d r hd B
  | @insert l S hl ih =>
    have hprime := hs l (mem_insert_self _ _)
    have co := hc l (mem_insert_self _ _)
    have step := split_pool N d r l co B (hb l (mem_insert_self _ _)) S
    have ih₀ := ih (fun i hi => hs i (mem_insert_of_mem hi))
      (fun i hi => hb i (mem_insert_of_mem hi))
    have ih₁ := ih₀ d r hd (fun i hi => hc i (mem_insert_of_mem hi))
    let error := fun b => ((Pool N (d*l) (join d l r b co) B S).card : ℚ) - mainTerm N (d*l) B S
    have ih₂ (b : ℕ) : |error b| ≤ budget B S := by
      apply ih₀ (d*l) _ (mul_pos hd hprime.pos)
      intro i hi
      have hh : i ∈ insert l S := mem_insert_of_mem hi
      exact Nat.coprime_mul_iff_left.mpr ⟨hc i hh,
        (Nat.coprime_primes hprime (hs i hh)).mpr (by rintro rfl; contradiction)⟩
    have es : |∑ b ∈ B l, error b| ≤ ((B l).card : ℚ) * budget B S := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      simpa using sum_le_sum (s:=B l) (fun b _ => ih₂ b)
    have e₁ : ((Pool N d r B (insert l S)).card : ℚ) - mainTerm N d B (insert l S) =
        (((Pool N d r B S).card : ℚ) - mainTerm N d B S) - ∑ b ∈ B l, error b := by
      have step' := congrArg (Nat.cast : ℕ → ℚ) step
      push_cast at step'
      unfold error mainTerm
      rw [prod_insert hl,sum_sub_distrib,sum_const,nsmul_eq_mul,← step']
      push_cast
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    rw [e₁,budget,prod_insert hl]
    refine (abs_sub _ _).trans ?_
    unfold budget at ih₁ es
    linarith







lemma short_control {B : ℕ → Finset ℕ} {S : Finset ℕ} {z : ℕ} (hz : 2 ≤ z)
    (ok : Ok B S) (hi : ∀ l ∈ S, l ≤ z) (tiny : ∀ l ∈ S, l ≤ 64) :
    Controlled B S (z^36) 4 := by
  intro k N d r hd co hn
  have hc : S.card ≤ 18 := by
    refine le_trans (card_le_card (show S ⊆ Nat.primesLE 64 from
      fun l hl => Nat.mem_primesLE.mpr ⟨tiny l hl,(ok l hl).1⟩)) ?_
    decide
  have hl : (1:ℚ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
  have hp : (0:ℚ) < z := by linarith
  have hb : budget B S ≤ (z:ℚ)^18 := by
    unfold budget
    apply le_trans _ (pow_le_pow_right₀ hl hc)
    rw [← prod_const]
    apply prod_le_prod₀ (by intros; positivity)
    intro l h
    exact_mod_cast (show 1+(B l).card ≤ z by have := (ok l h).2.2; have := hi l h; omega)
  have hM : 1 ≤ (z:ℚ)^18 * dens B S := by
    have hg : 1 ≤ (z:ℚ)^S.card * dens B S := by
      unfold dens
      rw [← prod_const,← prod_mul_distrib]
      apply one_le_prod₀
      intro l h
      have lh : (0:ℚ) < l := by exact_mod_cast (ok l h).1.pos
      have lc : ((B l).card : ℚ)+1 ≤ l := by exact_mod_cast (ok l h).2.2
      have lz : (l:ℚ) ≤ z := by exact_mod_cast hi l h
      have hm : 1 ≤ (l:ℚ)*(1-((B l).card : ℚ)/l) := by
        field_simp
        linarith
      refine hm.trans (mul_le_mul_of_nonneg_right lz ?_)
      rw [sub_nonneg,div_le_iff₀ lh,one_mul]
      linarith
    exact hg.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hl hc) (dens_bounds ok).1)
  have hN : (z:ℚ)^36*4^k ≤ (N:ℚ)/d := by
    rw [le_div_iff₀ (by exact_mod_cast hd : (0:ℚ)<d),mul_comm,← mul_assoc]
    exact_mod_cast hn
  have hmain : (4:ℚ)^k * z^18 ≤ mainTerm N d B S := by
    change (4:ℚ)^k * z^18 ≤ (N:ℚ)/d * dens B S
    calc
      _ ≤ ((4:ℚ)^k*z^18)*(z^18*dens B S) := le_mul_of_one_le_right (by positivity) hM
      _ = ((z:ℚ)^36*4^k)*dens B S := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hN (dens_bounds ok).1
  have he := discrepancy N B S (fun l h => (ok l h).1) (fun l h => (ok l h).2.1) d r hd co
  exact ⟨le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl)) hmain,
    le_trans (mul_le_mul_of_nonneg_left (he.trans hb) (by positivity)) hmain⟩

theorem full_control (B : ℕ → Finset ℕ) (z : ℕ) (S : Finset ℕ) (hz : 2 ≤ z)
    (ok : Ok B S) (hi : ∀ l ∈ S, l ≤ z) (four : ∀ l ∈ S, (B l).card ≤ 4) :
    Controlled B S (z^80) (z^2) := by
  induction z using Nat.strong_induction_on generalizing S with
  | ind z ih =>
    by_cases small : z ≤ 64
    · exact control_mono (short_control hz ok hi (fun l h => (hi l h).trans small))
        (Nat.pow_le_pow_right (by omega) (by decide)) (by nlinarith)
    have hs : 2 ≤ z.sqrt := Nat.le_sqrt.mpr (by omega)
    have hsq : z.sqrt ^ 2 ≤ z := by rw [sq]; exact Nat.sqrt_le z
    let P := S.filter (fun l => l ≤ max 64 z.sqrt)
    let T := S \ P
    have hP : P ⊆ S := filter_subset _ _
    have hT : T ⊆ S := sdiff_subset
    have eq : P ∪ T = S := union_sdiff_of_subset hP
    have ht (l : ℕ) (hl : l ∈ T) : max 64 z.sqrt < l := by
      have hh := (mem_sdiff.mp hl)
      exact lt_of_not_ge (fun h => hh.2 (mem_filter.mpr ⟨hh.1,h⟩))
    have ih' : Controlled B P (z^40) z := by
      have htop : ∀ l ∈ P, l ≤ max 64 z.sqrt := fun l h => (mem_filter.mp h).2
      have hgood : Ok B P := fun l h => ok l (hP h)
      by_cases sh : z.sqrt ≤ 64
      · simp only [max_eq_left sh] at htop
        exact control_mono (short_control hz hgood (fun l h => hi l (hP h)) htop)
          (Nat.pow_le_pow_right (by omega) (by decide)) (by omega)
      simp only [max_eq_right (not_le.mp sh).le] at htop
      have h := ih z.sqrt (Nat.sqrt_lt_self (by omega)) P hs hgood htop (fun i h => four i (hP h))
      exact control_mono h (by rw [show 80=2*40 by decide,pow_mul]; gcongr) hsq
    have lo (l : ℕ) (hl : l ∈ T) : 64 < l := (le_max_left _ _).trans_lt (ht l hl)
    have bound : ∀ l ∈ T, l ≤ z := fun l h => hi l (hT h)
    have tiny (l : ℕ) (h : l ∈ T) : ((B l).card : ℚ)/l ≤ 1/16 := by
      have h₁ : (64:ℚ) < l := by exact_mod_cast lo l h
      have h₂ : ((B l).card : ℚ) ≤ 4 := by exact_mod_cast four l (hT h)
      rw [div_le_iff₀ (by linarith : (0:ℚ) < l)]
      linarith
    have light : ∑ l ∈ T, ((B l).card : ℚ)/l ≤ 26/5 := by
      have h := high_harmonic (by omega : 64 < z) T (fun l h => (ok l (hT h)).1) (fun l h => (le_max_right _ _).trans_lt (ht l h)) bound (fun l h => lo l h)
      calc
        _ ≤ ∑ l ∈ T, 4 * ((1:ℚ)/l) := by
          apply sum_le_sum
          intro l hl
          rw [← mul_div_assoc,mul_one]
          exact div_le_div_of_nonneg_right (by exact_mod_cast four l (hT hl)) (by positivity)
        _ ≤ _ := by rw [← mul_sum]; linarith
    have h := fast_block (K:=20) ih' (show Ok B (P ∪ T) by rwa [eq])
      disjoint_sdiff (by omega : 0 < z)
      (by omega) bound (cost tiny (by push_cast; linarith))
    rw [eq] at h

    rw [← sq z] at h
    rwa [← pow_mul,← pow_add] at h

end Barycenter.Sifting

namespace Barycenter.Sifting
open Finset
set_option maxHeartbeats 1500000

def leftOver (B : ℕ → Finset ℕ) (N z : ℕ) : Finset ℕ :=
  Pool N 1 0 B z.primesLE

def model (B : ℕ → Finset ℕ) (N z : ℕ) : ℚ := mainTerm N 1 B z.primesLE

lemma one_hit {B : ℕ → Finset ℕ} {N z l : ℕ}
    (ctrl : Controlled B z.primesLE (z^80) (z^2))
    (hl : Nat.Prime l) (hlt : z < l) (len : l*z^82 ≤ N)
    (hb : ∀ b ∈ B l, b < l) (four : (B l).card ≤ 4) :
    (((leftOver B N z).filter (fun x => x%l ∈ B l)).card : ℚ) ≤
      5*model B N z*(1/l) := by
  have cop : ∀ i ∈ z.primesLE, l.Coprime i := by
    intro i hi
    have hh := Nat.mem_primesLE.mp hi
    exact (Nat.coprime_primes hl hh.2).mpr (by have := hh.1; omega)
  have size : l*z^80*(z^2)^1 ≤ N := by
    rw [pow_one,mul_assoc,← pow_add]; exact len
  have hm : mainTerm N l B z.primesLE = model B N z * (1/l) := by
    unfold model mainTerm
    push_cast
    ring
  have pos : 0 ≤ mainTerm N l B z.primesLE :=
    le_trans (by positivity) (ctrl 1 N l 0 hl.pos cop size).1
  have hit (b : ℕ) (h : b ∈ B l) :
      (((leftOver B N z).filter (fun x => x%l=b)).card : ℚ) ≤
        (5/4)*mainTerm N l B z.primesLE := by
    unfold leftOver
    rw [subpool (Nat.coprime_one_left l) (hb b h),one_mul]
    have hi := (ctrl 1 N l (join 1 l 0 b (Nat.coprime_one_left l)) hl.pos cop size).2
    have he := le_abs_self (err B z.primesLE N l (join 1 l 0 b (Nat.coprime_one_left l)))
    unfold err at hi he
    linarith
  rw [← sum_card_fiberwise_eq_card_filter _ (B l) (fun x => x%l),Nat.cast_sum]
  apply le_trans (sum_le_sum hit)
  rw [sum_const,nsmul_eq_mul]
  have h : ((B l).card:ℚ) ≤ 4 := by exact_mod_cast four
  apply le_trans (mul_le_mul_of_nonneg_right h (by positivity))
  rw [hm]
  exact le_of_eq (by ring)

lemma tail_loss {B : ℕ → Finset ℕ} {N z y R : ℕ} (hz : 2 ≤ z)
    (hzy : z ≤ y) (hyr : y ≤ R) (len : R*z^82 ≤ N) (ok : Ok B R.primesLE)
    (four : ∀ i, (B i).card ≤ 4) :
    ((leftOver B N y).card : ℚ) ≤ (leftOver B N R).card +
      5*model B N z*(∑ l ∈ R.primesLE \ y.primesLE, (1:ℚ)/l) := by
  let T := R.primesLE \ y.primesLE
  let H := fun l => (leftOver B N z).filter (fun x => x%l ∈ B l)
  have sub : leftOver B N y ⊆ leftOver B N R ∪ T.biUnion H := by
    intro x h
    obtain ⟨hx,hmod,hg⟩ := mem_filter.mp h
    by_cases h' : ∀ l ∈ R.primesLE, x%l ∉ B l
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,hmod,h'⟩)
    push Not at h'
    obtain ⟨l,hl,hit⟩ := h'
    have hT : l ∈ T := mem_sdiff.mpr ⟨hl,fun hm => hg l hm hit⟩
    have h₀ : x ∈ leftOver B N z :=
      mem_filter.mpr ⟨hx,hmod,fun i hi => hg i (Nat.primesLE_mono hzy hi)⟩
    exact mem_union_right _ (mem_biUnion.mpr ⟨l,hT,mem_filter.mpr ⟨h₀,hit⟩⟩)
  have bound : (leftOver B N y).card ≤ (leftOver B N R).card + ∑ l ∈ T, (H l).card :=
    le_trans (card_le_card sub) ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  have ctrl := full_control B z z.primesLE hz
    (fun l h => ok l (Nat.primesLE_mono (hzy.trans hyr) h))
    (fun l h => (Nat.mem_primesLE.mp h).1) (fun l _ => four l)
  have each (l : ℕ) (hl : l ∈ T) : ((H l).card : ℚ) ≤ 5*model B N z*(1/l) := by
    obtain ⟨hr,hy⟩ := mem_sdiff.mp hl
    have hp := Nat.mem_primesLE.mp hr
    have ht : y < l := lt_of_not_ge (fun h => hy (Nat.mem_primesLE.mpr ⟨h,hp.2⟩))
    exact one_hit ctrl hp.2 (hzy.trans_lt ht) ((Nat.mul_le_mul_right _ hp.1).trans len)
      (ok l hr).2.1 (four l)
  have h := (Nat.cast_le (α:=ℚ)).mpr bound
  rw [Nat.cast_add,Nat.cast_sum] at h
  rw [Finset.mul_sum]
  exact h.trans (add_le_add_right (sum_le_sum each) _)

end Barycenter.Sifting
namespace Barycenter
open Sifting Finset
set_option maxHeartbeats 1300000

def forbidden (a b l : ℕ) : Finset ℕ := {a%l,b%l,(l-a%l)%l,(l-b%l)%l}

lemma bounded (a b l : ℕ) : (forbidden a b l).card ≤ 4 := by
  unfold forbidden
  have h₁ := Finset.card_insert_le (a%l) ({b%l,(l-a%l)%l,(l-b%l)%l} : Finset ℕ)
  have h₂ := Finset.card_insert_le (b%l) ({(l-a%l)%l,(l-b%l)%l} : Finset ℕ)
  have h₃ := Finset.card_insert_le ((l-a%l)%l) ({(l-b%l)%l} : Finset ℕ)
  rw [Finset.card_singleton] at h₃
  omega

lemma forbidden_small {l : ℕ} (a b : ℕ) (hl : 0 < l) :
    ∀ x ∈ forbidden a b l, x < l := by
  simp only [forbidden,mem_insert,mem_singleton]
  rintro x (rfl|rfl|rfl|rfl) <;> exact Nat.mod_lt _ hl

lemma admissible {a b l x : ℕ} (hl : 0 < l)
    (good : x%l ∉ forbidden a b l) : Avoid a b l x := by
  simp only [forbidden,mem_insert,mem_singleton,not_or] at good
  have neg (c : ℕ) (hc : x%l ≠ (l-c%l)%l) : (c+x)%l ≠ 0 := by
    intro hz
    have h : c+x ≡ c+(l-c%l) [MOD l] := by
      have hh : c+(l-c%l) ≡ 0 [MOD l] := by
        have hle := Nat.mod_lt c hl
        have h' := (Nat.mod_modEq c l).add (Nat.ModEq.refl (l-c%l))
        rw [Nat.add_sub_of_le hle.le] at h'
        exact h'.symm.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _))
      exact (show c+x ≡ 0 [MOD l] from hz.trans (Nat.zero_mod _).symm).trans hh.symm
    exact hc (Nat.ModEq.add_left_cancel (Nat.ModEq.refl c) h)
  exact ⟨Ne.symm good.1,Ne.symm good.2.1,neg a good.2.2.1,neg b good.2.2.2⟩



lemma forbidden_ok {a b : ℕ} (h2 : a%2=b%2) (h3 : a%3=b%3) (z : ℕ) :
    Ok (forbidden a b) z.primesLE := by
  intro l hl
  have hp := (Nat.mem_primesLE.mp hl).2
  refine ⟨hp,forbidden_small a b hp.pos,?_⟩
  by_cases h : l = 2
  · subst l
    have hh : (2-b%2)%2 = b%2 := by omega
    simp [forbidden,h2,hh]
  by_cases h' : l = 3
  · subst l
    simp only [forbidden,h3,insert_idem,insert_eq_of_mem (mem_singleton_self _)]
    have h := Finset.card_insert_le (b%3) ({(3-b%3)%3} : Finset ℕ)
    rw [Finset.card_singleton] at h
    omega
  have hn : l ≠ 4 := by intro hf; subst l; norm_num at hp
  have := hp.two_le
  exact lt_of_le_of_lt (bounded a b l) (by omega)

lemma pool_positive {a b z n : ℕ} (hn : 262144 ≤ n) (hz : 3 ≤ z)
    (h2 : a%2=b%2) (h3 : a%3=b%3) (hu : z^83 ≤ n) :
    1 < (leftOver (forbidden a b) (n/2-2) z).card := by
  have ctrl := full_control _ z _ (by omega) (forbidden_ok h2 h3 z)
    (fun l h => (Nat.mem_primesLE.mp h).1) (fun l _ => bounded a b l)
  have size : 1*z^80*(z^2)^1 ≤ n/2-2 := by
    have h : z^82*3 ≤ n := by
      exact (Nat.mul_le_mul_left _ hz).trans (by rw [← pow_succ]; exact hu)
    rw [one_mul,pow_one,← pow_add,show (80:ℕ)+2=82 by decide]
    omega
  obtain ⟨hm,he⟩ := ctrl 1 (n/2-2) 1 0 (by decide)
    (fun l _ => Nat.coprime_one_left l) size
  have ha := neg_le_abs (err (forbidden a b) z.primesLE (n/2-2) 1 0)
  unfold err at ha he
  have h : (1:ℚ) < (leftOver (forbidden a b) (n/2-2) z).card := by
    unfold leftOver
    linarith
  exact_mod_cast h

lemma of_large_pool {a b z n : ℕ}
    (h : 1 < (leftOver (forbidden a b) (n/2-2) z).card) :
    ∃ x : ℕ, 0 < x ∧ x < n/2-2 ∧ ∀ l ∈ z.primesLE, Avoid a b l x := by
  obtain ⟨x,hx,hx'⟩ := exists_mem_notMem_of_card_lt_card
    (show ({0} : Finset ℕ).card < (leftOver (forbidden a b) (n/2-2) z).card by simpa using h)
  simp only [mem_singleton] at hx'
  obtain ⟨hN,_,hg⟩ := mem_filter.mp hx
  exact ⟨x,by omega,mem_range.mp hN,fun l hl =>
    admissible (Nat.mem_primesLE.mp hl).2.pos (hg l hl)⟩

def center (n e p : ℕ) : ℕ := 2*p+e+1-((2*p+e+1+(2*n+2*e))%3)
def classes (n e p : ℕ) := forbidden (center n e p) (2*n+2*e-center n e p)

lemma classes_ok {n e p : ℕ} (hn : 262144 ≤ n) (hm : Mid n p) (z : ℕ) :
    Ok (classes n e p) z.primesLE := by
  unfold classes center
  unfold Mid at hm
  exact forbidden_ok (by omega) (by omega) z

theorem pool_to_sieve {n e p z : ℕ} (hn : 262144 ≤ n) (hm : Mid n p)
    (h : 1 < (leftOver (classes n e p) (n/2-2) z).card) : SievedChild z.primesLE n e p := by
  unfold Mid at hm
  let m := 2*n+2*e
  let a := 2*p+e+1-((2*p+e+1+m)%3)
  let b := m-a
  have ha : 2*p+e ≤ a+1 ∧ a ≤ 2*p+e+1 := by unfold a; omega
  have hab : a+b=m := by unfold b m; omega
  have h2 : a%2=b%2 := by unfold m at hab; omega
  have h3 : a%3=b%3 := by unfold a at hab ⊢; omega
  obtain ⟨x,hx0,hx',good⟩ := of_large_pool (a:=a) (b:=b) (n:=n) h
  have ha' : x+1 < a := by omega
  have hb' : x+1 < b := by unfold m at hab; omega
  let T := z.primesLE
  have ap := rough_add (S := T) ha' (fun l hl => (good l hl).2.2.1)
  have bp := rough_add (S := T) hb' (fun l hl => (good l hl).2.2.2)
  have am := rough_sub (S := T) ha' (fun l hl => (good l hl).1)
  have bm := rough_sub (S := T) hb' (fun l hl => (good l hl).2.1)
  unfold m at hab
  have eqp : 2*n+2*e-(a+x) = b-x := by omega
  have eqm : 2*n+2*e-(a-x) = b+x := by omega
  by_cases hab' : a ≤ b
  · exact ⟨a+x,a-x,by omega,by omega,by omega,by unfold Mid; omega,
      by unfold Nat.dist; omega, ap, by rwa [eqp], am, by rwa [eqm]⟩
  · exact ⟨a-x,a+x,by omega,by omega,by omega,by unfold Mid; omega,
      by unfold Nat.dist; omega, am, by rwa [eqm], ap, by rwa [eqp]⟩








lemma rough_to_prime {u m : ℕ} (hu : u ≤ m) (hr : Rough m.sqrt.primesLE u) : u.Prime := by
  have h₁ := hr.1
  by_contra hp
  have hd := Nat.minFac_prime (by omega : u ≠ 1)
  have hsq := (Nat.le_div_iff_mul_le hd.pos).mp (Nat.minFac_le_div (by omega) hp)
  exact hr.2 _ (Nat.mem_primesLE.mpr ⟨Nat.le_sqrt.mpr (hsq.trans hu),hd⟩) (Nat.minFac_dvd u)

lemma to_child {n e p : ℕ} (h : SievedChild (2*n+2*e).sqrt.primesLE n e p) : Child n e p := by
  obtain ⟨q,r,hq,hr,ne,hc,hd,h₁,h₂,h₃,h₄⟩ := h
  exact ⟨q,r,⟨hq,rough_to_prime hq.le h₁,rough_to_prime (Nat.sub_le _ _) h₂⟩,
    ⟨hr,rough_to_prime hr.le h₃,rough_to_prime (Nat.sub_le _ _) h₄⟩,
    ne,hc,hd.trans (by decide)⟩

theorem threshold {n e p z y : ℕ} (hn : 262144 ≤ n) (hm : Mid n p)
    (hz : 2 ≤ z) (hzy : z ≤ y) (hyr : y ≤ (2*n+2*e).sqrt)
    (len : (2*n+2*e).sqrt * z^82 ≤ n/2-2)
    (mass : 1 + 5*model (classes n e p) (n/2-2) z *
      (∑ l ∈ (2*n+2*e).sqrt.primesLE \ y.primesLE, (1:ℚ)/l)
      < ((leftOver (classes n e p) (n/2-2) y).card : ℚ)) :
    Child n e p := by
  have loss := tail_loss hz hzy hyr len (classes_ok (e:=e) hn hm _)
    (fun l => bounded _ _ l)
  apply to_child
  apply pool_to_sieve hn hm
  have h : (1:ℚ) < (leftOver (classes n e p) (n/2-2) (2*n+2*e).sqrt).card := by linarith
  exact_mod_cast h


def Y := 83

theorem uniform_sieve {n e p z : ℕ} (hz : 3 ≤ z) (hn : 262144 ≤ n) (hm : Mid n p)
    (hu : z^83 ≤ n) : SievedChild z.primesLE n e p := by
  apply pool_to_sieve hn hm
  unfold Mid at hm
  unfold classes center
  exact pool_positive hn hz (by omega) (by omega) hu
lemma select_level (n y : ℕ) (hy : 1 ≤ y) :
    n < 8^y ∨ ∃ z, 8 ≤ z ∧ z ^ y ≤ n ∧ n < (z+1)^y := by
  have hex : ∃ k, n < (k+8)^y := by
    refine ⟨n,(by omega : n < n+8).trans_le ?_⟩
    exact (pow_one (n+8)).symm.le.trans (Nat.pow_le_pow_right (by omega) hy)
  have h : n < (Nat.find hex+8)^y := Nat.find_spec hex
  have hmin : ∀ j < Nat.find hex, ¬ n < (j+8)^y := fun j hj => Nat.find_min hex hj
  generalize Nat.find hex = i at h hmin
  cases i with
  | zero => exact Or.inl h
  | succ k =>
    rw [show k+1+8=k+8+1 by omega] at h
    exact Or.inr ⟨k+8,by omega,le_of_not_gt (hmin k (Nat.lt_succ_self k)),h⟩

lemma rough_bound {z u m : ℕ} (hu : u ≤ m)
    (hm : m < (z+1)^(Y+1)) (h : Rough z.primesLE u) :
    1 < u ∧ u.primeFactorsList.length ≤ 83 := by
  have hprod (xs : List ℕ) (hx : ∀ l ∈ xs, z+1 ≤ l) : (z+1)^xs.length ≤ xs.prod := by
    induction xs with
    | nil => simp
    | cons l xs ih =>
      rw [List.length_cons,List.prod_cons,pow_succ']
      exact Nat.mul_le_mul (hx l (by simp)) (ih (fun i hi => hx i (by simp [hi])))
  have low : (z+1)^u.primeFactorsList.length ≤ u := by
    refine (hprod _ ?_).trans_eq (Nat.prod_primeFactorsList (by have := h.1; omega : u ≠ 0))
    intro l hl
    have hh := Nat.prime_of_mem_primeFactorsList hl
    exact lt_of_not_ge (fun hlt => h.2 l (Nat.mem_primesLE.mpr ⟨hlt,hh⟩)
      (Nat.dvd_of_mem_primeFactorsList hl))
  refine ⟨h.1,?_⟩
  have lt : u.primeFactorsList.length < Y+1 := by
    by_contra! hge
    exact (not_le_of_gt hm) ((Nat.pow_le_pow_right (by omega) hge).trans (low.trans hu))
  exact Nat.le_of_lt_succ lt

def Almost (u : ℕ) : Prop := 1 < u ∧ u.primeFactorsList.length ≤ 83

theorem four_almost {n p e : ℕ} (hn : 262144 ≤ n) (hm : Mid n p) (he : e ≤ 1) :
    let m := 2*n+2*e
    ∃ q r : ℕ, q < m ∧ r < m ∧ q ≠ r ∧ Mid m q ∧ Nat.dist (q+r) (4*p+2*e) ≤ 2 ∧
      Almost q ∧ Almost (m-q) ∧ Almost r ∧ Almost (m-r) := by
  have hx : ∃ z, 7 ≤ z ∧ n < (z+1)^Y ∧ SievedChild z.primesLE n e p := by
    rcases select_level n Y (by decide) with small | ⟨z,hz,hk,hk'⟩
    · refine ⟨7,le_rfl,small,sieve hn hm _ (fun l h => (Nat.mem_primesLE.mp h).2) ?_⟩
      exact le_trans (by decide) hn
    · refine ⟨z,by omega,hk',?_⟩
      exact uniform_sieve (by omega) hn hm hk
  obtain ⟨z,hz,hn',hw⟩ := hx
  have upper : 2*n+2*e < (z+1)^(Y+1) := by
    rw [pow_succ]
    have := Nat.mul_le_mul_left ((z+1)^Y) (by omega : 8 ≤ z+1)
    omega
  obtain ⟨q,r,hq,hr,ne,hc,hd,h₁,h₂,h₃,h₄⟩ := hw
  exact ⟨q,r,hq,hr,ne,hc,hd,rough_bound hq.le upper h₁,
    rough_bound (Nat.sub_le _ _) upper h₂,rough_bound hr.le upper h₃,
    rough_bound (Nat.sub_le _ _) upper h₄⟩





end Barycenter

-- BVKernel
namespace Barycenter.BV
open Sifting Finset Real Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1024

structure Data where
  N : ℕ
  D : ℕ
  mass : ℝ
  f : ℕ → ℝ
  B : ℕ → Finset ℕ
  E : ℕ → ℝ

variable (X : Data)
def actual (S : Finset ℕ) (d r : ℕ) := ∑ i∈Pool X.N d r X.B S, X.f i
def rate (l : ℕ) : ℝ := (X.B l).card / (l.totient:ℝ)
def base (S : Finset ℕ) (d : ℕ) := X.mass / (d.totient:ℝ) * ∏ l∈S, (1-rate X l)
def dif (S : Finset ℕ) (d r : ℕ) := actual X S d r - base X S d
def remain (S : Finset ℕ) (d : ℕ) : ℝ :=
  ∑ T∈S.powerset, (4:ℝ)^T.card * X.E (d*∏ l∈T,l)
def Ready := 0 ≤ X.mass ∧ (∀ i, 0 ≤ X.f i) ∧ (∀ i, 0 ≤ X.E i) ∧
  ∀ d r, 0 < d → d ≤ X.D → Nat.Coprime r d → |dif X ∅ d r| ≤ X.E d
def Valid (S : Finset ℕ) := ∀ l∈S, Nat.Prime l ∧
  (∀ b∈X.B l, b < l ∧ Nat.Coprime b l) ∧ (X.B l).card ≤ 4 ∧ rate X l < 1

lemma remain_add {l : ℕ} {S : Finset ℕ} (hl : l ∉ S) (d : ℕ) :
    remain X (insert l S) d = remain X S d + 4*remain X S (d*l) := by
  unfold remain
  rw [sum_powerset_insert hl,mul_sum]
  congr 1
  refine sum_congr rfl fun T hT => ?_
  have ht : l ∉ T := fun he => hl (mem_powerset.mp hT he)
  rw [prod_insert ht,card_insert_of_notMem ht,pow_succ,← mul_assoc d]
  ring

lemma remain_mono (h : Ready X) {S T : Finset ℕ} (sub : S ⊆ T) (d : ℕ) :
    remain X S d ≤ remain X T d :=
  sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr sub)
    (fun _ _ _ => mul_nonneg (by positivity) (h.2.2.1 _))

lemma join_prime {d l r b : ℕ} (co : d.Coprime l) (hr : r.Coprime d) (hb : b.Coprime l) :
    (join d l r b co).Coprime (d*l) := by
  obtain ⟨h₁,h₂⟩ := (Nat.chineseRemainder co r b).property
  apply Nat.coprime_mul_iff_right.mpr
  exact ⟨h₁.gcd_eq.trans hr,h₂.gcd_eq.trans hb⟩

lemma actual_split (d r l : ℕ) (co : d.Coprime l)
    (hb : ∀ b ∈ X.B l, b < l) (S : Finset ℕ) :
    actual X (insert l S) d r + ∑ b ∈ X.B l, actual X S (d*l) (join d l r b co) =
      actual X S d r := by
  unfold actual
  have eq : Pool X.N d r X.B (insert l S) =
      (Pool X.N d r X.B S).filter (fun x => x%l ∉ X.B l) := by
    ext x
    simp only [Pool,mem_filter,forall_mem_insert]
    tauto
  rw [eq,add_comm]
  have ef : (∑ b ∈ X.B l, ∑ x ∈ Pool X.N (d*l) (join d l r b co) X.B S, X.f x) =
      ∑ x ∈ (Pool X.N d r X.B S).filter (fun x => x%l ∈ X.B l), X.f x := by
    rw [← sum_fiberwise_eq_sum_filter _ (X.B l) (fun x => x%l)]
    exact sum_congr rfl fun b hb' => by rw [subpool co (hb b hb')]
  rw [ef]
  exact sum_filter_add_sum_filter_not _ _ _

lemma base_mul {d l : ℕ} (co : d.Coprime l) (S : Finset ℕ) :
    (X.B l).card*base X S (d*l) = base X S d * rate X l := by
  unfold base rate
  rw [Nat.totient_mul co,Nat.cast_mul]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

lemma split_bound {d l r : ℕ} {S : Finset ℕ} (co : d.Coprime l) (hl : l ∉ S)
    (hb : ∀ b ∈ X.B l, b < l) {A : ℝ}
    (ha : ∀ b∈X.B l, |dif X S (d*l) (join d l r b co)| ≤ A) :
    |dif X (insert l S) d r| ≤ |dif X S d r| + (X.B l).card * A := by
  have eq : dif X (insert l S) d r + ∑ b ∈ X.B l, dif X S (d*l) (join d l r b co) =
      dif X S d r := by
    unfold dif
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,base_mul X co]
    have h := actual_split X d r l co hb S
    unfold base
    rw [prod_insert hl]
    linarith
  rw [eq_sub_of_add_eq eq]
  have hh := (abs_sum_le_sum_abs _ _).trans (sum_le_sum ha)
  rw [sum_const,nsmul_eq_mul] at hh
  exact (abs_sub _ _).trans (add_le_add_right hh _)

end
end Barycenter.BV

-- BVControl
namespace Barycenter.BV
open Sifting Finset Real Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1024

variable (X : Data)
def Strong (S : Finset ℕ) (C L : ℕ) := ∀ k d r : ℕ, 0 < d → r.Coprime d →
  (∀ l∈S, d.Coprime l) → d*C*L^k ≤ X.D →
  (4:ℝ)^k*(|dif X S d r|-remain X S d) ≤ base X S d

lemma degrade {S : Finset ℕ} {C L P Q : ℕ} (h : Strong X S C L) (a : C ≤ P) (b : L ≤ Q) :
    Strong X S P Q := fun k d r hd hr co hsize => h k d r hd hr co ((by gcongr : d*C*L^k ≤ d*P*Q^k).trans hsize)

lemma remain_pos (h : Ready X) (S : Finset ℕ) (d : ℕ) : 0 ≤ remain X S d :=
  sum_nonneg (fun _ _ => mul_nonneg (by positivity) (h.2.2.1 _))

lemma diff_step {d l r : ℕ} {S : Finset ℕ} (h : Ready X) (ok : Valid X (insert l S))
    (co : d.Coprime l) (hl : l ∉ S) {A : ℝ}
    (ha : ∀ b∈X.B l, |dif X S (d*l) (join d l r b co)|-remain X S (d*l) ≤ A) :
    |dif X (insert l S) d r|-remain X (insert l S) d ≤
      (|dif X S d r|-remain X S d) + (X.B l).card * A := by
  have hv := ok l (mem_insert_self _ _)
  have he := split_bound X (r:=r) co hl (fun b hb => (hv.2.1 b hb).1)
    (fun b hb => sub_le_iff_le_add.mp (ha b hb))
  have hl₄ : ((X.B l).card:ℝ) ≤ 4 := by exact_mod_cast hv.2.2.1
  rw [remain_add X hl]
  linarith [mul_le_mul_of_nonneg_right hl₄ (remain_pos X h S (d*l))]

lemma positive (h : Ready X) {S : Finset ℕ} (ok : Valid X S) (d : ℕ) : 0 ≤ base X S d :=
  mul_nonneg (div_nonneg h.1 (by positivity)) (prod_nonneg fun l hl => sub_nonneg.mpr (ok l hl).2.2.2.le)

lemma short_exact (h : Ready X) {S : Finset ℕ} (ok : Valid X S)
    (d r : ℕ) (hd : 0 < d) (hr : r.Coprime d) (co : ∀ l∈S, d.Coprime l)
    (hs : d*(∏ l∈S,l) ≤ X.D) : |dif X S d r|-remain X S d ≤ 0 := by
  induction S using Finset.induction_on generalizing d r with
  | empty =>
    simp only [prod_empty,mul_one] at hs
    simpa [remain] using sub_nonpos.mpr (h.2.2.2 d r hd hs hr)
  | @insert l S hl ih =>
    have hp := (ok l (mem_insert_self _ _))
    have h₀ : Valid X S := fun i hi => ok i (mem_insert_of_mem hi)
    have h₁ := co l (mem_insert_self _ _)
    have h₂ : ∀ i∈S,d.Coprime i := fun i hi => co i (mem_insert_of_mem hi)
    have h₃ : ∀ i∈S,(d*l).Coprime i := by
      intro i hi
      exact Nat.Coprime.mul_left (h₂ i hi)
        ((Nat.coprime_primes hp.1 (h₀ i hi).1).mpr (by rintro rfl; contradiction))
    rw [prod_insert hl,← mul_assoc] at hs
    have h₄ := ih h₀ d r hd hr h₂ ((Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right d hp.1.pos)).trans hs)
    refine le_trans (diff_step X h ok h₁ hl (A:=0) (fun b hb =>
      ih h₀ (d*l) _ (Nat.mul_pos hd hp.1.pos) (join_prime h₁ hr (hp.2.1 b hb).2) h₃ hs)) ?_
    simpa using h₄

lemma base_case (h : Ready X) {S : Finset ℕ} (ok : Valid X S) {z : ℕ} (hz : 2 ≤ z)
    (hi : ∀ l∈S, l≤z) (lo : ∀ l∈S, l≤64) : Strong X S (z^64) 1 := by
  have hc : S.card ≤ 64 := by
    have sub : S ⊆ Icc 1 64 := fun i hi => mem_Icc.mpr ⟨(ok i hi).1.pos,lo i hi⟩
    exact (card_le_card sub).trans (by decide)
  have hu : ∏ l∈S,l ≤ z^64 := by
    refine le_trans (prod_le_prod₀ (fun i _ => Nat.zero_le i) hi) ?_
    rw [prod_const]
    exact Nat.pow_le_pow_right (by omega) hc
  intro k d r hd hr co hs
  rw [one_pow,mul_one] at hs
  exact (mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (short_exact X h ok d r hd hr co ((Nat.mul_le_mul_left d hu).trans hs))).trans (positive X h ok d)

end
end Barycenter.BV

-- BVBlock
namespace Barycenter.BV
open Sifting Finset Real Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1024

variable (X : Data)
def bump (S : Finset ℕ) := ∏ i∈S,(1+4*rate X i)
lemma bump_ge (T : Finset ℕ) : 1 ≤ bump X T := by
  apply one_le_prod₀
  intro i _
  unfold rate
  exact le_add_of_nonneg_right (by positivity)

lemma raw_nonneg (h : Ready X) (S : Finset ℕ) (d r : ℕ) : 0 ≤ actual X S d r :=
  sum_nonneg fun _ _ => h.2.1 _

lemma grow {S T : Finset ℕ} {C L W : ℕ}
    (h : Ready X) (ctrl : Strong X S C L) (ok : Valid X (S ∪ T)) (dis : Disjoint S T)
    (w : 0<W) (large : 1≤L) (bound : ∀ l∈T,l≤W)
    (d r k : ℕ) (hd : 0<d) (hr : r.Coprime d) (co : ∀ l∈S∪T,d.Coprime l)
    (hn : d*C*(L*W)^k ≤ X.D) :
    (4:ℝ)^k*(|dif X (S ∪ T) d r|-remain X (S ∪ T) d) ≤ 2*base X S d*bump X T := by
  induction T using Finset.induction_on generalizing k d r with
  | empty =>
    simp only [union_empty] at *
    have ln : L ≤ L*W := by simpa using Nat.mul_le_mul_left L (show 1 ≤ W from w)
    have hh := ctrl k d r hd hr co (le_trans (by gcongr) hn)
    simp only [bump,prod_empty,mul_one]
    linarith [positive X h ok d]
  | @insert l T hl ih =>
    have sub : S ∪ T ⊆ S ∪ insert l T := union_subset_union (Subset.refl _) (subset_insert _ _)
    have hp := ok l (mem_union_right _ (mem_insert_self _ _))
    have co' : ∀ i ∈ S ∪ T, d.Coprime i := fun i hi => co i (sub hi)
    have cp := co l (mem_union_right _ (mem_insert_self _ _))
    have nmem : l ∉ S ∪ T := by
      exact fun h => (mem_union.mp h).elim
        (fun hs => disjoint_left.mp dis hs (mem_insert_self _ _)) hl
    specialize ih (fun i hi => ok i (sub hi)) (Disjoint.mono_right (subset_insert _ _) dis)
      (fun i hi => bound i (mem_insert_of_mem hi))
    cases k with
    | zero =>
      have ss : S ⊆ S ∪ insert l T := subset_union_left
      have hc : ∀ i ∈ S, d.Coprime i := fun i hi => co i (ss hi)
      have he := ctrl 0 d r hd hr hc (by simpa using hn)
      have hu : actual X (S ∪ insert l T) d r ≤ actual X S d r := by
        apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => h.2.1 i)
        intro x hx
        obtain ⟨hx,hm,hf⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨hx,hm,fun l hl => hf l (ss hl)⟩
      have hpos := positive X h (S:=S) (fun i hi => ok i (ss hi)) d
      have hbase : base X (S∪insert l T) d ≤ base X S d := by
        unfold base
        rw [prod_union dis,← mul_assoc]
        apply mul_le_of_le_one_right hpos
        apply prod_le_one₀
        · exact fun i hi => sub_nonneg.mpr (ok i (mem_union_right _ hi)).2.2.2.le
        intro i _
        unfold rate
        exact sub_le_self _ (by positivity)
      have hge := le_mul_of_one_le_right (show 0 ≤ 2*base X S d by positivity) (bump_ge X (insert l T))
      simp only [pow_zero,one_mul,dif] at he ⊢
      rw [sub_le_iff_le_add,abs_le]
      constructor
      · linarith [raw_nonneg X h (S∪insert l T) d r,remain_pos X h (S∪insert l T) d]
      · linarith [le_abs_self (actual X S d r-base X S d),remain_mono X h ss d,positive X h ok d]
    | succ k =>
      have co'' : ∀ i ∈ S ∪ T, (d*l).Coprime i := by
        intro i hi
        exact Nat.coprime_mul_iff_left.mpr ⟨co' i hi,
          (Nat.coprime_primes hp.1 (ok i (sub hi)).1).mpr (by rintro rfl; contradiction)⟩
      have hn' : d*l*C*(L*W)^k ≤ X.D := by
        have le : l ≤ L*W := (bound l (mem_insert_self _ _)).trans
          (by simpa using Nat.mul_le_mul_right W large)
        calc
          _ ≤ d*(L*W)*C*(L*W)^k := by gcongr
          _ = d*C*(L*W)^(k+1) := by ring
          _ ≤ X.D := hn
      have e₁ := ih d r (k+1) hd hr co' hn
      rw [union_insert] at ok ⊢
      let A := 2*base X S (d*l)*bump X T/4^k
      have ha (b : ℕ) (hb : b∈X.B l) :
          |dif X (S∪T) (d*l) (join d l r b cp)| - remain X (S∪T) (d*l) ≤ A := by
        unfold A
        rw [le_div_iff₀ (by positivity),mul_comm]
        exact ih (d*l) _ k (mul_pos hd hp.1.pos) (join_prime cp hr (hp.2.1 b hb).2) co'' hn'
      have e₂ := diff_step X h ok cp nmem ha
      refine (mul_le_mul_of_nonneg_left e₂ (by positivity : 0 ≤ (4:ℝ)^(k+1))).trans ?_
      rw [mul_add]
      refine (add_le_add_left e₁ _).trans_eq ?_
      have eg : bump X (insert l T) = (1+4*rate X l)*bump X T := prod_insert hl
      rw [eg,pow_succ]
      unfold A
      field_simp
      linarith [congrArg (fun y => y * bump X T) (base_mul X cp S)]

end
end Barycenter.BV

-- BVLevels
namespace Barycenter.BV
open Sifting Finset Real Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1024

variable (X : Data)
def gain (T : Finset ℕ) := ∏ i∈T, (1-rate X i)
lemma toll {T : Finset ℕ} {K : ℕ}
    (tiny : ∀ l ∈ T, rate X l ≤ 1/16)
    (weight : 15/2*(∑ l ∈ T, rate X l) + 1 ≤ 2*(K:ℝ)) :
    2 * bump X T ≤ 4^K * gain X T := by
  let f := rate X
  have hf i : 0 ≤ f i := by unfold f rate; positivity
  have hs i (hi : i ∈ T) : f i ≤ 1/16 := tiny i hi
  have hstep (i : ℕ) (hi : i ∈ T) :
      1+4*f i ≤ Real.exp (5*f i) * (1-f i) := by
    have h := hs i hi
    have h₀ := hf i
    have e := Real.add_one_le_exp (5/2*f i)
    have h₂ : (1+5/2*f i)^2 ≤ Real.exp (5*f i) := by
      rw [show 5*f i = 5/2*f i + 5/2*f i by ring,Real.exp_add, sq, add_comm 1]
      exact mul_self_le_mul_self (by linarith) e
    have h₃ := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ 1-f i by linarith)
    nlinarith [mul_nonneg (sq_nonneg (f i)) (show 0 ≤ 1-5*f i by linarith)]
  have hprod := prod_le_prod₀ (s:=T) (fun i _ => by have := hf i; linarith) hstep
  rw [prod_mul_distrib,← Real.exp_sum,← mul_sum] at hprod
  have hlog : 2*Real.exp (5*∑ i ∈ T,f i) ≤ (4:ℝ)^K := by
    have hw : 15/2*(∑ i ∈ T,f i)+1 ≤ 2*(K:ℝ) := weight
    have ht : 0 ≤ ∑ i ∈ T, f i := sum_nonneg (fun i _ => hf i)
    have hl : 2/3 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hn : (1:ℝ) ≤ 2*K := by linarith
    rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_mul (by norm_num)
      (Real.exp_pos _).ne',Real.log_exp,Real.log_pow,show Real.log 4 = 2*Real.log 2 by rw [show (4:ℝ)=2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]; ring]
    nlinarith
  have hd : 0 ≤ ∏ i ∈ T, (1-f i) := prod_nonneg (fun i hi => by linarith [hs i hi])

  refine le_trans (mul_le_mul_of_nonneg_left hprod (by norm_num : (0:ℝ) ≤ 2)) ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hlog hd

lemma block {S T : Finset ℕ} {C L W K : ℕ}
    (h : Ready X) (ctrl : Strong X S C L) (ok : Valid X (S ∪ T)) (dis : Disjoint S T)
    (w : 0<W) (large : 1≤L) (bound : ∀ l∈T,l≤W)
    (hc : 2 * bump X T ≤ 4^K * gain X T) :
    Strong X (S∪T) (C*(L*W)^K) (L*W) := by
  intro k d r hd hr co hn
  have hn' : d*C*(L*W)^(k+K) ≤ X.D := by
    rw [pow_add]
    apply le_trans _ hn
    exact le_of_eq (by ring)
  have he := grow X h ctrl ok dis w large bound d r (k+K) hd hr co hn'
  have main : base X (S∪T) d = base X S d * gain X T := by
    unfold base gain; rw [prod_union dis,mul_assoc]
  have hpos := positive X h (S:=S) (fun i hi => ok i (mem_union_left _ hi)) d
  rw [main]
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<4^K by positivity)
  rw [pow_add] at he
  linarith [mul_le_mul_of_nonneg_left hc hpos]

theorem all_levels (h : Ready X) (z : ℕ) (S : Finset ℕ) (hz : 2 ≤ z)
    (ok : Valid X S) (hi : ∀ l ∈ S, l ≤ z) (four : ∀ l ∈ S, 64 < l → rate X l ≤ 4/(l:ℝ)) :
    Strong X S (z^128) (z^2) := by
  induction z using Nat.strong_induction_on generalizing S with
  | ind z ih =>
    by_cases small : z ≤ 64
    · exact degrade X (base_case X h ok hz hi (fun l h => (hi l h).trans small))
        (Nat.pow_le_pow_right (by omega) (by decide)) (by nlinarith)
    have hs : 2 ≤ z.sqrt := Nat.le_sqrt.mpr (by omega)
    have hsq : z.sqrt ^ 2 ≤ z := by rw [sq]; exact Nat.sqrt_le z
    let P := S.filter (fun l => l ≤ max 64 z.sqrt)
    let T := S \ P
    have hP : P ⊆ S := filter_subset _ _
    have hT : T ⊆ S := sdiff_subset
    have eq : P ∪ T = S := union_sdiff_of_subset hP
    have ht (l : ℕ) (hl : l ∈ T) : max 64 z.sqrt < l := by
      have hh := (mem_sdiff.mp hl)
      exact lt_of_not_ge (fun h => hh.2 (mem_filter.mpr ⟨hh.1,h⟩))
    have ih' : Strong X P (z^64) z := by
      have htop : ∀ l ∈ P, l ≤ max 64 z.sqrt := fun l h => (mem_filter.mp h).2
      have hgood : Valid X P := fun l h => ok l (hP h)
      by_cases sh : z.sqrt ≤ 64
      · simp only [max_eq_left sh] at htop
        exact degrade X (base_case X h hgood hz (fun l h => hi l (hP h)) htop)
          (Nat.pow_le_pow_right (by omega) (by decide)) (by omega)
      simp only [max_eq_right (not_le.mp sh).le] at htop
      have h := ih z.sqrt (Nat.sqrt_lt_self (by omega)) P hs hgood htop (fun i h => four i (hP h))
      exact degrade X h (by rw [show 128=2*64 by decide,pow_mul]; gcongr) hsq
    have lo (l : ℕ) (hl : l ∈ T) : 64 < l := (le_max_left _ _).trans_lt (ht l hl)
    have bound : ∀ l ∈ T, l ≤ z := fun l h => hi l (hT h)

    have h₄ (l : ℕ) (hl : l∈T) := four l (hT hl) (lo l hl)
    have tiny (l : ℕ) (hl : l∈T) : rate X l ≤ 1/16 := by
      have h₁ : (64:ℝ) < l := by exact_mod_cast lo l hl
      refine (h₄ l hl).trans ?_
      rw [div_le_iff₀ (by linarith : 0 < (l:ℝ))]
      linarith
    have light : ∑ l ∈ T, rate X l ≤ 26/5 := by
      have hh := high_harmonic (by omega : 64 < z) T (fun l h => (ok l (hT h)).1)
        (fun l h => (le_max_right _ _).trans_lt (ht l h)) bound lo
      rw [← Rat.cast_le (K:=ℝ)] at hh
      push_cast at hh
      refine (sum_le_sum h₄).trans ?_
      have e (l : ℕ) : 4/(l:ℝ) = 4*(1/l) := by ring
      simp_rw [e]
      rw [← mul_sum]
      linarith
    have hb := block X (K:=20) h ih' (show Valid X (P ∪ T) by rwa [eq])
      disjoint_sdiff (by omega : 0 < z)
      (by omega) bound (toll X tiny (by push_cast; linarith))
    rw [eq,← sq z,← pow_mul,← pow_add] at hb
    exact degrade X hb (Nat.pow_le_pow_right (by omega) (by decide)) le_rfl

end
end Barycenter.BV

-- BVMertens
namespace Barycenter.Sifting
open Finset Real
set_option maxHeartbeats 1600000

lemma product_factorial (T : Finset ℕ) (N : ℕ) (hs : ∀ l ∈ T, Nat.Prime l) :
    ∏ l ∈ T, l^(N/l) ∣ N.factorial := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert l T hl ih =>
    rw [prod_insert hl]
    have hp := hs l (mem_insert_self _ _)
    have hT : ∀ i ∈ T, Nat.Prime i := fun i hi => hs i (mem_insert_of_mem hi)
    have hco : (l^(N/l)).Coprime (∏ i ∈ T, i^(N/i)) :=
      Nat.Coprime.prod_right (fun i hi =>
        Nat.Coprime.pow _ _ ((Nat.coprime_primes hp (hT i hi)).mpr (by rintro rfl; contradiction)))
    refine hco.mul_dvd_of_dvd_of_dvd ?_ (ih hT)
    refine dvd_trans ?_ (Nat.factorial_dvd_factorial (Nat.mul_div_le N l))
    rw [hp.pow_dvd_iff_le_factorization (Nat.factorial_pos _).ne',
      Nat.factorization_factorial_mul hp]
    omega



lemma log_weight {N : ℕ} (hN : 0 < N) (T : Finset ℕ)
    (hs : ∀ l ∈ T, Nat.Prime l) (hhi : ∀ l ∈ T, l ≤ N) :
    ∑ l ∈ T, log (l:ℝ)/l ≤ log (N:ℝ) + log 4 := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have hprod := (Nat.le_of_dvd (Nat.factorial_pos N)
    (product_factorial T N hs)).trans (Nat.factorial_le_pow N)
  have he : (∏ l ∈ T, (l:ℝ)^(N/l)) ≤ (N:ℝ)^N := by exact_mod_cast hprod
  have hp (l : ℕ) (hl : l ∈ T) : 0 < (l:ℝ) := by exact_mod_cast (hs l hl).pos
  have hp' (l : ℕ) (hl : l ∈ T) : 0 < (l:ℝ)^(N/l) := pow_pos (hp l hl) _
  have hlog := Real.log_le_log (prod_pos hp') he
  rw [Real.log_prod (fun l hl => (hp' l hl).ne'),Real.log_pow] at hlog
  simp only [Real.log_pow] at hlog
  have ht := theta_bound T hn.le hs (fun l h => by exact_mod_cast hhi l h)
  apply le_of_mul_le_mul_left _ hn
  rw [mul_sum,mul_add]
  have h (l : ℕ) (hl : l ∈ T) :
      (N:ℝ)*(log (l:ℝ)/l) ≤ ((N/l:ℕ):ℝ)*log l + log l := by
    have lt := hp l hl
    have hd : (N:ℝ) ≤ (l:ℝ)*(((N/l:ℕ):ℝ)+1) := by
      exact_mod_cast (Nat.lt_mul_div_succ N (hs l hl).pos).le
    have hle : (N:ℝ)/l ≤ ((N/l:ℕ):ℝ)+1 := by
      rw [div_le_iff₀ lt,mul_comm]
      exact hd
    rw [mul_div_left_comm,← mul_one (log (l:ℝ))] 
    have hmul := mul_le_mul_of_nonneg_left hle
      (log_nonneg (by exact_mod_cast (hs l hl).one_lt.le : (1:ℝ) ≤ l))
    linarith
  refine (sum_le_sum h).trans ?_
  rw [sum_add_distrib]
  linarith

noncomputable def reserve (b m : ℝ) : ℝ := (m-b-log 4)/b + log b

lemma reserve_step {b c m : ℝ} (hb : 0 < b) (hbc : b ≤ c) (hm : m ≤ b+log 4) :
    reserve b m ≤ reserve c m := by
  have hc := hb.trans_le hbc
  have h₁ : (m-b-log 4)/b ≤ (m-b-log 4)/c := by
    rw [div_le_div_iff₀ hb hc]
    exact mul_le_mul_of_nonpos_left hbc (by linarith)
  have h₂ := Real.log_le_sub_one_of_pos (div_pos hb hc)
  rw [Real.log_div hb.ne' hc.ne'] at h₂
  unfold reserve
  rw [show (m-c-log 4)/c=(m-b-log 4)/c + b/c - 1 by field_simp; ring]
  linarith

lemma abel_sharp (T : Finset ℕ) {N : ℕ} (hN : 16 ≤ N)
    (hs : ∀ l ∈ T, Nat.Prime l) (hlo : ∀ l ∈ T, 16 < l) (hhi : ∀ l ∈ T, l ≤ N) :
    ∑ l ∈ T, (1:ℝ)/l ≤
    reserve (log N) (∑ l ∈ T, log (l:ℝ)/l) - reserve (log 16) 0 := by
  induction T using Finset.induction_on_max generalizing N with
  | empty =>
    simp only [sum_empty,sub_nonneg]
    apply reserve_step (log_pos (by norm_num))
    · exact Real.log_le_log (by norm_num) (by exact_mod_cast hN)
    exact add_nonneg (log_nonneg (by norm_num)) (log_nonneg (by norm_num))
  | insert l T hlt ih =>
    have ha := hlo l (mem_insert_self _ _)
    have hl : 0 < log (l:ℝ) := log_pos (by exact_mod_cast (show 1 < l by omega))
    have hp : 0 < (l:ℝ) := by exact_mod_cast (show 0<l by omega)
    have hmax : ∀ i ∈ insert l T, i ≤ l := by
      intro i hi
      rcases mem_insert.mp hi with rfl|h
      · exact le_rfl
      exact (hlt i h).le
    have huv := hhi l (mem_insert_self _ _)
    have hstep := reserve_step hl (Real.log_le_log hp (by exact_mod_cast huv : (l:ℝ) ≤ N))
      (log_weight (by omega) _ hs hmax)
    refine le_trans ?_ (sub_le_sub_right hstep _)
    specialize ih ha.le (fun i hi => hs i (mem_insert_of_mem hi))
      (fun i hi => hlo i (mem_insert_of_mem hi)) (fun i hi => (hlt i hi).le)
    have hn : l ∉ T := fun h => (lt_irrefl _) (hlt l h)
    rw [sum_insert hn,sum_insert hn]
    refine (add_le_add_right ih _).trans ?_
    apply le_of_eq
    unfold reserve
    field_simp
    ring

lemma mertens_upper (T : Finset ℕ) {N : ℕ} (hN : 16 ≤ N)
    (hs : ∀ l ∈ T, Nat.Prime l) (hlo : ∀ l ∈ T, 16 < l) (hhi : ∀ l ∈ T, l ≤ N) :
    ∑ l ∈ T, (1:ℝ)/l ≤ log (log N) + 1/2 := by
  have h := abel_sharp T hN hs hlo hhi
  have ht := log_weight (by omega) T hs hhi
  have hn : 0 < log (N:ℝ) := log_pos (by exact_mod_cast (show 1<N by omega))
  have hneg := div_nonpos_of_nonpos_of_nonneg
    (show (∑ l ∈ T, log (l:ℝ)/l) - log N - log 4 ≤ 0 by linarith) hn.le
  have h16 : log 16 = 4*log 2 := by rw [show (16:ℝ)=2^4 by norm_num,Real.log_pow]; norm_num
  have h4 : log 4 = 2*log 2 := by rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]; norm_num
  have hlarge : 1 ≤ log (log 16) := by
    rw [Real.le_log_iff_exp_le (log_pos (by norm_num))]
    linarith [Real.exp_one_lt_d9,Real.log_two_gt_d9]
  have ratio : (0-log 16-log 4)/log 16 = -(3/2:ℝ) := by
    rw [div_eq_iff (log_pos (by norm_num : (1:ℝ)<16)).ne']
    linarith
  unfold reserve at h
  linarith



lemma square_sum (T : Finset ℕ) {a : ℕ} (ha : 14 ≤ a) (odd : a%2=0)
    (hs : ∀ l ∈ T, Nat.Prime l) (hlo : ∀ l ∈ T, a < l) :
    ∑ l ∈ T, (1:ℚ)/((l:ℚ)*l) ≤ 1/(2*a) := by
  induction T using Finset.induction_on_min generalizing a with
  | empty => simp
  | insert l T hlt ih =>
    have hn : l ∉ T := fun h => (lt_irrefl _) (hlt l h)
    have h₀ := hlo l (mem_insert_self _ _)
    have ho := ((hs l (mem_insert_self _ _)).eq_two_or_odd).resolve_left (by omega)
    have lower (i : ℕ) (hi : i ∈ T) : l+1 < i := by
      have := hlt i hi
      have := (hs i (mem_insert_of_mem hi)).eq_two_or_odd
      omega
    specialize ih (by omega : 14 ≤ l+1) (by omega) (fun i h => hs i (mem_insert_of_mem h)) lower
    rw [sum_insert hn]
    apply le_trans (add_le_add_right ih _)
    push_cast
    have hr : (a:ℚ)+1 ≤ l := by exact_mod_cast h₀
    have hp : (0:ℚ) < a := by exact_mod_cast (show 0<a by omega)
    have hl : (1:ℚ) < l := by linarith
    have ht : 1/(2*((l:ℚ)-1)) ≤ 1/(2*a) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    apply le_trans _ ht
    have : 0 < (l:ℚ)-1 := by linarith
    field_simp
    linarith



lemma log_local {l : ℕ} (hl : 16 < l) :
    -(4*(1/(l:ℝ)) + 24*(1/((l:ℝ)*l))) ≤ log (1-4/(l:ℝ)) := by
  have h : (16:ℝ) < l := by exact_mod_cast hl
  have hp : 0 < (l:ℝ) := by linarith
  have ht : 0 < 1-4/(l:ℝ) := by field_simp; linarith
  have hab := Real.log_le_sub_one_of_pos (inv_pos.mpr ht)
  rw [Real.log_inv] at hab
  have aux : (1-4/(l:ℝ))⁻¹ - 1 ≤ 4*(1/(l:ℝ)) + 24*(1/((l:ℝ)*l)) := by
    apply le_of_mul_le_mul_right _ ht
    rw [sub_mul,inv_mul_cancel₀ ht.ne']
    field_simp
    linarith
  linarith

lemma high_density (T : Finset ℕ) {N : ℕ} (hN : 16 ≤ N)
    (hs : ∀ l ∈ T, Nat.Prime l) (hlo : ∀ l ∈ T, 16 < l) (hhi : ∀ l ∈ T, l ≤ N) :
    1/(27*(log N)^4) ≤ ∏ l ∈ T, (1-4/(l:ℝ)) := by
  have h := mertens_upper T hN hs hlo hhi
  have hsq := square_sum T (by decide : 14 ≤ 16) (by decide) hs hlo
  rw [← Rat.cast_le (K:=ℝ)] at hsq
  push_cast at hsq
  have hp (l : ℕ) (hl : l ∈ T) : 0 < 1 - 4/(l:ℝ) := by
    have aux : (16:ℝ) < l := by exact_mod_cast hlo l hl
    rw [sub_pos,div_lt_iff₀ (by linarith : 0 < (l:ℝ))]
    linarith
  have ht := sum_le_sum (s:=T) (fun l hl => log_local (hlo l hl))
  rw [sum_neg_distrib,sum_add_distrib,← mul_sum,← mul_sum] at ht
  have hn : 0 < log (N:ℝ) := log_pos (by exact_mod_cast (show 1<N by omega))
  rw [← Real.log_le_log_iff (by positivity) (prod_pos hp),Real.log_prod
    (fun l hl => (hp l hl).ne'),Real.log_div (by norm_num) (by positivity),
    Real.log_mul (by norm_num) (by positivity),Real.log_pow,Real.log_one]
  have h27 : 3 ≤ log 27 := by
    rw [show (27:ℝ)=3^3 by norm_num,Real.log_pow]
    have : 1 ≤ log 3 := (Real.le_log_iff_exp_le (by norm_num)).mpr Real.exp_one_lt_three.le
    push_cast; linarith
  push_cast
  linarith

end Barycenter.Sifting

-- BVAP
namespace Barycenter.BV
open Sifting Finset Real Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1024

open AnalyticNumberTheory.PrimeDistribution
def loc (x d r : ℕ) := (Icc 1 x).filter fun p => p.Prime ∧ p ≡ r [MOD d]

lemma loc_eq (x d r : ℕ) : thetaAP x d r = ∑ p∈loc x d r, log p := by
  simp only [thetaAP,loc,Nat.floor_natCast]

lemma loc_size {x d : ℕ} (hd : 0<d) (hx : d ≤ x) (r : ℕ) :
    ((loc x d r).card:ℝ) ≤ 3*(x:ℝ)/d := by
  let B := fun _ : ℕ => (∅:Finset ℕ)
  have sub : loc x d r ⊆ Pool (x+1) d r B ∅ := by
    intro i hi
    obtain ⟨h,_,hi⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp h).2),hi,by simp⟩
  have h := (abs_le.mp (base_error (x+1) d r hd B)).2
  rw [← Rat.cast_le (K:=ℝ)] at h
  push_cast at h
  have hd' : (0:ℝ)<d := by exact_mod_cast hd
  have hx' : (d:ℝ)≤x := by exact_mod_cast hx
  have hd1 : (1:ℝ)≤d := by exact_mod_cast hd
  refine le_trans (b:=((Pool (x+1) d r B ∅).card:ℝ)) (by exact_mod_cast card_le_card sub) ?_
  rw [sub_le_comm,le_div_iff₀ hd'] at h
  rw [le_div_iff₀ hd']
  linarith

lemma max_bound {x d : ℕ} (hd : 0<d) (hx : d ≤ x) (hl : 1 ≤ log x) :
    maxThetaAPError x d ≤ (4*x*log x)/(d.totient:ℝ) := by
  rw [maxThetaAPError,dite_eq_left (show 1 ≤ d from hd)]
  apply sup'_le
  intro r _
  rw [loc_eq]
  have hp : 0 < (d.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd
  have hl' : 0 ≤ log x := by linarith
  have hu : ∑ i∈loc x d r, log i ≤ (3*x/d)*log x := by
    refine le_trans (sum_le_sum (g:=fun _ => log x) ?_) ?_
    · intro i hi
      have h := mem_Icc.mp (mem_filter.mp hi).1
      exact log_le_log (by exact_mod_cast h.1) (by exact_mod_cast h.2)
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (loc_size hd hx r) hl'
  have hh := hu.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left (by positivity) hp (by exact_mod_cast Nat.totient_le d)) hl')
  have h₀ : 0 ≤ ∑ i∈loc x d r, log i :=
    sum_nonneg fun _ h => log_nonneg (by exact_mod_cast (mem_Icc.mp (mem_filter.mp h).1).1)
  rw [abs_le]
  constructor
  · have hh₁ : (x:ℝ)/d.totient ≤ 4*x*log x/d.totient := by
      exact div_le_div_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α:=ℝ) x]) hp.le
    linarith
  have hh₂ : (3*x:ℝ)/d.totient*log x ≤ 4*x*log x/d.totient := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith [show 0 ≤ (x:ℝ)*log x by positivity]) hp.le
  linarith [show 0 ≤ (x:ℝ)/d.totient by positivity]

lemma tot_prod {T : Finset ℕ} (hs : ∀ l∈T, Nat.Prime l) :
    (∏ l∈T,l).totient = ∏ l∈T,l.totient := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert l T hl ih =>
    have hp := hs l (mem_insert_self _ _)
    have ht : ∀ i∈T, Nat.Prime i := fun _ hi => hs _ (mem_insert_of_mem hi)
    have hc : l.Coprime (∏ i∈T,i) :=
      Nat.Coprime.prod_right fun i hi => (Nat.coprime_primes hp (ht i hi)).mpr (by rintro rfl; contradiction)
    rw [prod_insert hl,prod_insert hl,Nat.totient_mul hc,ih ht]

end
end Barycenter.BV

-- BVWeight
namespace Barycenter.BV
open Sifting Finset Real Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1024

open AnalyticNumberTheory.PrimeDistribution
def cut (x D d : ℕ) := if d ≤ D then maxThetaAPError x d else 0
def errsum (x D z : ℕ) : ℝ :=
  ∑ T∈z.primesLE.powerset, (4:ℝ)^T.card * cut x D (∏ l∈T,l)

lemma cut_pos (x D d : ℕ) : 0 ≤ cut x D d := by
  unfold cut
  split
  · exact maxThetaAPError_nonneg _ _
  exact le_rfl

lemma crude {x z : ℕ} (hx : 16 ≤ x) (hz : z ≤ x) :
    ∑ l∈z.primesLE, (1:ℝ)/l ≤ log (log x) + 17 := by
  let A := z.primesLE.filter fun i => 16 < i
  let B := z.primesLE.filter fun i => ¬ 16 < i
  have ht := mertens_upper A hx (fun i hi => (Nat.mem_primesLE.mp (mem_filter.mp hi).1).2)
    (fun _ hi => (mem_filter.mp hi).2) (fun _ hi => (Nat.mem_primesLE.mp (mem_filter.mp hi).1).1.trans hz)
  have hs : B ⊆ Icc 1 16 := by
    intro i hi
    exact mem_Icc.mpr ⟨(Nat.mem_primesLE.mp (mem_filter.mp hi).1).2.pos,le_of_not_gt (mem_filter.mp hi).2⟩
  have hb : ∑ l∈B,(1:ℝ)/l ≤ 16 := by
    refine (sum_le_sum (g:=fun _ => (1:ℝ)) ?_).trans ?_
    · intro i hi
      exact div_le_self (by norm_num) (by exact_mod_cast (mem_Icc.mp (hs hi)).1)
    rw [sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast ((card_le_card hs).trans (by decide : (Icc 1 16 : Finset ℕ).card ≤ 16))
  rw [← sum_filter_add_sum_filter_not z.primesLE (fun i => 16 < i)]
  change ∑ l∈A,(1:ℝ)/l + ∑ l∈B,(1:ℝ)/l ≤ _
  linarith

lemma wedge {x z : ℕ} (hx : 16 ≤ x) (hl : 1 ≤ log x) (hz : z ≤ x) :
    ∑ T∈z.primesLE.powerset,(16:ℝ)^T.card / ((∏ i∈T,i).totient:ℝ)
      ≤ exp 544 * (log x)^32 := by
  have eq : (∑ T∈z.primesLE.powerset,(16:ℝ)^T.card / ((∏ i∈T,i).totient:ℝ)) =
      ∏ l∈z.primesLE, (1+16/(l.totient:ℝ)) := by
    rw [prod_one_add]
    refine sum_congr rfl fun T hT => ?_
    rw [prod_div_distrib,prod_const,tot_prod (fun i hi => (Nat.mem_primesLE.mp (mem_powerset.mp hT hi)).2),
      Nat.cast_prod]
  rw [eq]
  have hu (l : ℕ) (hl : l∈z.primesLE) : 1 + 16/(l.totient:ℝ) ≤ exp (32*(1/(l:ℝ))) := by
    have hp := (Nat.mem_primesLE.mp hl).2
    have hp' : (2:ℝ) ≤ l := by exact_mod_cast hp.two_le
    have ht : 0 < (l.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hp.pos
    have hb : (l:ℝ) ≤ 2*l.totient := by
      rw [Nat.totient_prime hp]
      have := hp.two_le
      exact_mod_cast (show l ≤ 2*(l-1) by omega)
    have h₀ : 16/(l.totient:ℝ) ≤ 32*(1/(l:ℝ)) := by
      rw [← mul_div_assoc,mul_one,div_le_div_iff₀ ht (by linarith)]
      linarith
    linarith [Real.add_one_le_exp (32*(1/(l:ℝ)))]
  refine (prod_le_prod₀ (fun i _ => by positivity) hu).trans ?_
  rw [← Real.exp_sum,← mul_sum]
  have he := Real.exp_le_exp.mpr (show 32*(∑ l∈z.primesLE,(1:ℝ)/l) ≤ 544+32*log (log x) by
    linarith [crude hx hz])
  rw [Real.exp_add,show (32:ℝ)=(↑(32:ℕ):ℝ) by norm_num,Real.exp_nat_mul (log (log x)) 32,
    Real.exp_log (by linarith : 0 < log x)] at he
  exact he

lemma small_sum {x D z : ℕ} :
    ∑ T∈z.primesLE.powerset, cut x D (∏ l∈T,l) ≤
      ∑ d∈Icc 1 D, maxThetaAPError x d := by
  let f := fun T : Finset ℕ => ∏ i∈T,i
  let A := z.primesLE.powerset.filter fun T => f T ≤ D
  have hp (T : Finset ℕ) (hT : T∈A) : ∀ i∈T, Nat.Prime i :=
    fun _ h => (Nat.mem_primesLE.mp (mem_powerset.mp (mem_filter.mp hT).1 h)).2
  have sub : A.image f ⊆ Icc 1 D := by
    intro i hi
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hi
    exact mem_Icc.mpr ⟨prod_pos (fun l hl => (hp T hT l hl).pos),(mem_filter.mp hT).2⟩
  have inj : Set.InjOn f A := by
    intro T hT U hU h
    exact (Nat.primeFactors_prod (hp T hT)).symm.trans
      ((congrArg Nat.primeFactors h).trans (Nat.primeFactors_prod (hp U hU)))
  have h := sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => maxThetaAPError_nonneg x i)
  rw [sum_image inj] at h
  unfold cut
  rw [← sum_filter]
  exact h

end
end Barycenter.BV

-- BVCS
namespace Barycenter.BV
open Sifting Finset Real Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1024

open AnalyticNumberTheory.PrimeDistribution
lemma second {x D z : ℕ} (hx : 16 ≤ x) (hl : 1 ≤ log x) (hz : z ≤ x) (hd : D ≤ x) :
    ∑ T∈z.primesLE.powerset, (16:ℝ)^T.card * cut x D (∏ l∈T,l) ≤
      4*x*log x*(exp 544 * (log x)^32) := by
  let A := (4:ℝ)*x*log x
  have hl' : 0 ≤ log x := by linarith
  have ha : 0 ≤ A := by unfold A; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (wedge hx hl hz) ha)
  rw [mul_sum]
  apply sum_le_sum
  intro T hT
  let d := ∏ i∈T,i
  have hp : 0 < d := prod_pos fun i hi => (Nat.mem_primesLE.mp (mem_powerset.mp hT hi)).2.pos
  have he : cut x D d ≤ A/d.totient := by
    unfold cut
    split
    next h => exact max_bound hp (h.trans hd) hl
    exact div_nonneg ha (by positivity)
  exact (mul_le_mul_of_nonneg_left he (by positivity : 0≤(16:ℝ)^T.card)).trans_eq (by unfold d; ring)

theorem cs {x D z : ℕ} (hx : 16 ≤ x) (hl : 1 ≤ log x) (hz : z ≤ x) (hd : D ≤ x) :
    (errsum x D z)^2 ≤ (∑ d∈Icc 1 D, maxThetaAPError x d) *
      (4*x*log x*(exp 544 * (log x)^32)) := by
  let f (T : Finset ℕ) := cut x D (∏ l∈T,l)
  let L (T : Finset ℕ) := Real.sqrt (f T)
  let R (T : Finset ℕ) := (4:ℝ)^T.card * L T
  have h₀ (T : Finset ℕ) : L T ^ 2 = f T := Real.sq_sqrt (cut_pos _ _ _)
  have h₁ (T : Finset ℕ) : L T * R T = (4:ℝ)^T.card * f T := by
    unfold R
    rw [mul_left_comm,← sq,h₀]
  have h₂ (T : Finset ℕ) : R T ^ 2 = (16:ℝ)^T.card * f T := by
    unfold R
    rw [mul_pow,pow_right_comm,h₀]
    norm_num
  have h := sum_mul_sq_le_sq_mul_sq z.primesLE.powerset L R
  simp_rw [h₁,h₂,h₀] at h
  refine h.trans (mul_le_mul small_sum (second hx hl hz hd) ?_ ?_)
  · exact sum_nonneg fun i _ => mul_nonneg (by positivity) (cut_pos _ _ _)
  exact sum_nonneg fun i _ => maxThetaAPError_nonneg _ _

lemma range_ok (B : ℝ) :
    ∀ᶠ x : ℕ in atTop, ∀ D : ℕ, D^3 ≤ x →
      (D:ℝ) ≤ (x:ℝ)^(1/2:ℝ)/(log x)^B := by
  have hc := tendsto_natCast_atTop_atTop (R:=ℝ)
  have h := (isLittleO_log_rpow_rpow_atTop B (by norm_num : (0:ℝ)<1/6)).tendsto_div_nhds_zero
  filter_upwards [hc.eventually (h.eventually (gt_mem_nhds zero_lt_one)),
    eventually_ge_atTop (2:ℕ)] with x hh hx D hD
  have hx' : (1:ℝ)<x := by exact_mod_cast hx
  have hl : 0 < log x := log_pos hx'
  change (log x)^B / (x:ℝ)^(1/6:ℝ) < 1 at hh
  rw [div_lt_one (by positivity)] at hh
  have hu : (D:ℝ) ≤ (x:ℝ)^(1/3:ℝ) := by
    apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ)≠0) (by positivity)
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
    exact_mod_cast hD
  rw [le_div_iff₀ (by positivity)]
  refine (mul_le_mul hu hh.le (by positivity) (by positivity)).trans_eq ?_
  rw [← Real.rpow_add (by positivity)]
  norm_num

theorem endpoint_error :
    ∀ᶠ x : ℕ in atTop, ∀ D z : ℕ, 1 ≤ D → D^3 ≤ x → z ≤ x →
      errsum x D z * (log x)^6 ≤ x := by
  obtain ⟨B,C,hC,h⟩ := bombieriVinogradov_theta (47:ℝ)
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [range_ok B,hg.eventually_ge_atTop 1,hg.eventually_ge_atTop (4*C*exp 544),
    eventually_ge_atTop (16:ℕ)] with x h₀ hl he hx D z hd hD hz
  change 1 ≤ log x at hl
  change 4*C*exp 544 ≤ log x at he
  have hp : 0 < log x := by linarith
  have hb := h (by exact_mod_cast (show 2 ≤ x by omega)) (by exact_mod_cast hd) (h₀ D hD)
  rw [Nat.floor_natCast,show (47:ℝ)=((47:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hb
  have hd' : D ≤ x := (Nat.le_self_pow (by decide : (3:ℕ)≠0) D).trans hD
  have hc := (cs hx hl hz hd').trans (mul_le_mul_of_nonneg_right hb (by positivity))
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (by positivity)
  rw [mul_pow]
  refine le_trans (mul_le_mul_of_nonneg_right hc (sq_nonneg _)) ?_
  have h₁ := he.trans (show log x ≤ (log x)^2 by nlinarith)
  field_simp
  linarith [mul_le_mul_of_nonneg_left h₁ (sq_nonneg (x:ℝ))]

end
end Barycenter.BV

-- BVInterval
namespace Barycenter.BV
open Sifting Finset Real Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1024

open AnalyticNumberTheory.PrimeDistribution
def intervalWeight (u i : ℕ) := if u < i ∧ i.Prime then log i else 0
def system (u v D : ℕ) (B : ℕ → Finset ℕ) : Data where
  N := v+1
  D := D
  mass := (v:ℝ)-u
  f := intervalWeight u
  B := B
  E := fun d => cut v D d + cut u D d

lemma actual_eq {u v : ℕ} (hu : u ≤ v) (D d r : ℕ) (B : ℕ → Finset ℕ) :
    actual (system u v D B) ∅ d r = thetaAP v d r - thetaAP u d r := by
  rw [loc_eq,loc_eq]
  have sub : loc u d r ⊆ loc v d r := filter_subset_filter _ (Icc_subset_Icc le_rfl hu)
  rw [← sum_sdiff_eq_sub sub]
  change (∑ i∈Pool (v+1) d r B ∅, if u < i ∧ i.Prime then log i else 0) = _
  rw [← sum_filter]
  refine sum_congr ?_ (fun _ _ => rfl)
  ext i
  simp [loc,Pool]
  have hp : i.Prime → 1 ≤ i := fun h => h.pos
  grind

lemma input {u v : ℕ} (hu : u ≤ v) (D : ℕ) (B : ℕ → Finset ℕ) :
    Ready (system u v D B) := by
  refine ⟨sub_nonneg.mpr (by exact_mod_cast hu : (u:ℝ)≤v),?_,?_,?_⟩
  · intro i
    change 0 ≤ intervalWeight u i
    unfold intervalWeight
    split
    next h => exact log_nonneg (by exact_mod_cast h.2.pos)
    exact le_rfl
  · intro i
    exact add_nonneg (cut_pos _ _ _) (cut_pos _ _ _)
  intro d r hd hs hr
  change d ≤ D at hs
  rw [dif,actual_eq hu,base,prod_empty,mul_one]
  change |thetaAP v d r - thetaAP u d r - ((v:ℝ)-u)/d.totient| ≤ cut v D d + cut u D d
  simp only [cut,ite_eq_left hs]
  rw [sub_div,sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add (abs_thetaAP_sub_le_maxThetaAPError v hd hr)
    (abs_thetaAP_sub_le_maxThetaAPError u hd hr))

lemma rem_eq (u v D z : ℕ) (B : ℕ → Finset ℕ) :
    remain (system u v D B) z.primesLE 1 = errsum v D z + errsum u D z := by
  simp only [remain,system,one_mul,mul_add,sum_add_distrib,errsum]

lemma found {u v D z : ℕ} {B : ℕ → Finset ℕ}
    (ha : 0 < actual (system u v D B) z.primesLE 1 0) :
    ∃ q, u < q ∧ q ≤ v ∧ q.Prime ∧ ∀ l∈z.primesLE, q%l ∉ B l := by
  by_contra hn
  apply (not_le.mpr ha)
  apply sum_nonpos
  intro i hi
  obtain ⟨hi,_,hc⟩ := mem_filter.mp hi
  have hu : i ≤ v := Nat.le_of_lt_succ (mem_range.mp hi)
  change intervalWeight u i ≤ 0
  unfold intervalWeight
  split
  next h => exact False.elim (hn ⟨i,h.1,hu,h.2,hc⟩)
  exact le_rfl

end
end Barycenter.BV

-- BVFloor
namespace Barycenter.BV
open Sifting Finset Real Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1024

def cap : ℝ := 16^16 * 27
lemma cap_pos : 1 ≤ cap := by unfold cap; norm_num
def Mild (X : Data) (S : Finset ℕ) := Valid X S ∧ ∀ l∈S, 16 < l → rate X l ≤ 4/(l:ℝ)

lemma floor_small {X : Data} {T : Finset ℕ} (ok : Valid X T) (hi : ∀ l∈T, l≤16) :
    1/(16:ℝ)^16 ≤ gain X T := by
  have hc : T.card ≤ 16 := by
    have sub : T ⊆ Icc 1 16 := fun i h => mem_Icc.mpr ⟨(ok i h).1.pos,hi i h⟩
    exact (card_le_card sub).trans (by decide)
  have he (l : ℕ) (hl : l∈T) : (1:ℝ)/16 ≤ 1-rate X l := by
    have hp : 0 < (l.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (ok l hl).1.pos
    have hr := (ok l hl).2.2.2
    rw [rate,div_lt_iff₀ hp,one_mul] at hr
    have h₁ : (X.B l).card+1 ≤ l.totient := Nat.succ_le_of_lt (by exact_mod_cast hr)
    have h₂ : ((X.B l).card:ℝ)+1 ≤ l.totient := by exact_mod_cast h₁
    have h₃ : (l.totient:ℝ)≤16 := by exact_mod_cast (Nat.totient_le l).trans (hi l hl)
    rw [rate,le_sub_comm,div_le_iff₀ hp]
    linarith
  refine le_trans ?_ (prod_le_prod₀ (fun _ _ => by norm_num) he)
  rw [prod_const,div_pow,one_pow]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hc)

lemma floor_mass {X : Data} {z : ℕ} (h : Ready X) (hz : 16 ≤ z) (ok : Mild X z.primesLE) :
    X.mass ≤ cap * (log z)^4 * base X z.primesLE 1 := by
  let T := z.primesLE.filter (fun i => 16 < i)
  let A := z.primesLE.filter (fun i => ¬ 16 < i)
  have hT : T ⊆ z.primesLE := filter_subset _ _
  have hA : A ⊆ z.primesLE := filter_subset _ _
  have hl : 0 < log z := log_pos (by exact_mod_cast (show 1<z by omega))
  have hd := high_density T hz (fun _ h => (Nat.mem_primesLE.mp (hT h)).2)
    (fun _ h => (mem_filter.mp h).2) (fun _ h => (Nat.mem_primesLE.mp (hT h)).1)
  have hh : 1/(27*(log z)^4) ≤ gain X T := by
    refine hd.trans (prod_le_prod₀ ?_ (fun i hi =>
      sub_le_sub_left (ok.2 i (hT hi) (mem_filter.mp hi).2) 1))
    intro i hi
    have hu : (16:ℝ)< i := by exact_mod_cast (mem_filter.mp hi).2
    rw [sub_nonneg,div_le_iff₀ (by linarith : (0:ℝ)< i)]
    linarith
  have hs := floor_small (X:=X) (T:=A) (fun i hi => ok.1 i (hA hi))
    (fun _ hi => le_of_not_gt (mem_filter.mp hi).2)
  have he : 1/(cap*(log z)^4) ≤ gain X z.primesLE := by
    have h₀ := mul_le_mul hh hs (by positivity) (le_trans (by positivity) hh)
    unfold gain T A at h₀
    rw [prod_filter_mul_prod_filter_not] at h₀
    refine le_trans (le_of_eq ?_) h₀
    unfold cap; field_simp
  have hc : 0 < cap := by linarith [cap_pos]
  rw [div_le_iff₀ (by positivity)] at he
  unfold base
  rw [Nat.totient_one,Nat.cast_one,div_one]
  unfold gain at he
  linarith [mul_le_mul_of_nonneg_left he h.1]

end
end Barycenter.BV

-- BVSieve
namespace Barycenter.BV
open Sifting Finset Real Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1024

lemma scale_error :
    ∀ᶠ x : ℕ in atTop, ∀ D z : ℕ, 1 ≤ D → D^3 ≤ x → 16 ≤ z → z ≤ x →
      256*(cap * (log z)^4) * errsum x D z ≤ x := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [endpoint_error,hg.eventually_ge_atTop (256*cap)] with x he hh D z hd hD hl hz
  have hc := cap_pos
  change 256*cap ≤ log x at hh
  have hl' : (1:ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
  have h₀ : 0 ≤ log z := Real.log_nonneg hl'
  have h₁ : log z ≤ log x := Real.log_le_log (by linarith) (by exact_mod_cast hz)
  have h₂ : 256*cap ≤ (log x)^2 := hh.trans (by nlinarith)
  have h₃ : 256*(cap*(log z)^4) ≤ (log x)^6 := by
    rw [← mul_assoc,show (6:ℕ)=2+4 by rfl,pow_add]
    exact mul_le_mul h₂ (pow_le_pow_left₀ h₀ h₁ _) (by positivity) (by positivity)
  have hp : 0 ≤ errsum x D z := sum_nonneg fun i _ => mul_nonneg (by positivity) (cut_pos _ _ _)
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left h₃ hp).trans (he D z hd hD hz)

theorem interval_prime :
    ∀ᶠ u : ℕ in atTop, ∀ v z : ℕ, u < v → v ≤ 32*(v-u) → 16 ≤ z → z^390 ≤ u →
      ∀ B : ℕ → Finset ℕ, Mild (system u v (z^130) B) z.primesLE →
      ∃ q, u < q ∧ q ≤ v ∧ q.Prime ∧ ∀ l∈z.primesLE, q%l ∉ B l := by
  obtain ⟨a,ha⟩ := eventually_atTop.1 scale_error
  filter_upwards [eventually_ge_atTop a] with u hu v z hv len hz hs B ok
  let D := z^130
  let X := system u v D B
  have hd : 1 ≤ D := Nat.one_le_pow _ _ (by omega)
  have hD : D^3 ≤ u := by unfold D; rw [← pow_mul]; exact hs
  have hu' : z ≤ u := (Nat.le_self_pow (by decide : (390:ℕ)≠0) z).trans hs
  have h₀ := ha u hu D z hd hD hz hu'
  have h₁ := ha v (hu.trans hv.le) D z hd (hD.trans hv.le) hz (hu'.trans hv.le)
  have h : Ready X := input hv.le D B
  have hb := floor_mass h hz ok
  have ct := all_levels X h z z.primesLE (by omega) ok.1
    (fun _ hi => (Nat.mem_primesLE.mp hi).1) (fun i hi hh => ok.2 i hi (by omega))
  have ht := ct 1 1 0 (by decide) (by decide) (fun _ _ => Nat.coprime_one_left _)
    (by change 1*z^128*(z^2)^1 ≤ z^130; rw [one_mul,pow_one,← pow_add])
  rw [pow_one,dif] at ht
  have hc : 0 < cap := by linarith [cap_pos]
  have hl : 0 < log z := Real.log_pos (by exact_mod_cast (show 1<z by omega))
  let C := cap*(log z)^4
  have hp : 0 < C := by unfold C; positivity
  have hm : (v:ℝ)-u ≤ C * base X z.primesLE 1 := hb
  have h₂ : 256*C*remain X z.primesLE 1 ≤ (v:ℝ)+u := by
    unfold X C
    rw [rem_eq,mul_add]
    exact add_le_add h₁ h₀
  have hl' : (v:ℝ) ≤ 32*((v:ℝ)-u) := by
    have : (v:ℝ)+32*u ≤ 32*v := by exact_mod_cast (show v+32*u ≤ 32*v by omega)
    linarith
  have hv' : (u:ℝ)<v := by exact_mod_cast hv
  have h₃ := le_trans (mul_le_mul_of_nonneg_left
    (neg_le_abs (actual X z.primesLE 1 0-base X z.primesLE 1)) (by norm_num : (0:ℝ)≤4))
    (by linarith : 4*|actual X z.primesLE 1 0-base X z.primesLE 1| ≤
      base X z.primesLE 1 + 4*remain X z.primesLE 1)
  apply found (D:=D)
  change 0 < actual X z.primesLE 1 0
  apply pos_of_mul_pos_right _ hp.le
  linarith [mul_le_mul_of_nonneg_left h₃ hp.le]

end
end Barycenter.BV

-- BVRoots
namespace Barycenter.BV
open Sifting Finset Real Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1024

def third (y m l : ℕ) := (y%l+(l-m%l))%l
def roots (y m l : ℕ) : Finset ℕ := ({y%l,m%l,third y m l} : Finset ℕ).erase 0

lemma size (y m l : ℕ) : (roots y m l).card ≤ 3 :=
  (card_le_card (erase_subset _ _)).trans ((card_insert_le _ _).trans
    (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp))))

lemma small_size {y m : ℕ} (hy : y%2=0) (hm : m%2=0) (h3 : m%3=0 ∨ y%3=m%3) :
    (roots y m 2).card = 0 ∧ (roots y m 3).card ≤ 1 := by
  constructor
  · simp [roots,third,hy,hm]
  rcases h3 with h|h
  · have e : third y m 3 = y%3 := by simp [third,h]
    rw [roots,h,e]
    have he : ({y%3,0,y%3} : Finset ℕ).erase 0 ⊆ {y%3} := by
      intro i hi
      simp at hi ⊢
      grind
    exact (card_le_card he).trans (by simp)
  have e : third y m 3 = 0 := by
    unfold third
    rw [h,Nat.add_sub_of_le (Nat.mod_lt m (by decide : 0<3)).le,Nat.mod_self]
  rw [roots,h,e]
  have he : ({m%3,m%3,0} : Finset ℕ).erase 0 ⊆ {m%3} := by
    intro i hi
    simp at hi ⊢
    grind
  exact (card_le_card he).trans (by simp)

lemma works {y m : ℕ} (hy : y%2=0) (hm : m%2=0) (h3 : m%3=0 ∨ y%3=m%3)
    (u v D z : ℕ) : Mild (system u v D (roots y m)) z.primesLE := by
  have hp (l : ℕ) (hl : l∈z.primesLE) := (Nat.mem_primesLE.mp hl).2
  constructor
  · intro l hl
    have p := hp l hl
    refine ⟨p,?_,(size y m l).trans (by decide),?_⟩
    · change ∀ b∈roots y m l, b < l ∧ b.Coprime l
      intro b hb
      obtain ⟨ne,hr⟩ := mem_erase.mp hb
      have hlt : b < l := by
        simp only [mem_insert,mem_singleton] at hr
        rcases hr with rfl|rfl|rfl <;> exact Nat.mod_lt _ p.pos
      exact ⟨hlt,(p.coprime_iff_not_dvd.mpr (fun h => (Nat.le_of_dvd (by omega) h).not_gt hlt)).symm⟩
    have ht : 0 < (l.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr p.pos
    rw [rate,div_lt_iff₀ ht,one_mul]
    change ((roots y m l).card:ℝ) < l.totient
    rw [Nat.totient_prime p]
    obtain ⟨h₂,h₃⟩ := small_size hy hm h3
    have h₄ := size y m l
    have hc : l=2 ∨ l=3 ∨ 5≤l := by
      have := p.two_le
      have : l ≠ 4 := fun he => (by decide : ¬ Nat.Prime 4) (he ▸ p)
      omega
    exact_mod_cast (show (roots y m l).card < l-1 by rcases hc with rfl|rfl|h <;> omega)
  intro l hl hi
  have ht : 0 < (l.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (hp l hl).pos
  rw [rate,div_le_div_iff₀ ht (by positivity)]
  change ((roots y m l).card:ℝ)*l ≤ 4*(l.totient:ℝ)
  have hb : ((roots y m l).card:ℝ) ≤ 3 := by exact_mod_cast size y m l
  have hh : (3:ℝ)*l ≤ 4*(l.totient:ℝ) := by
    rw [Nat.totient_prime (hp l hl)]
    exact_mod_cast (show 3*l≤4*(l-1) by omega)
  exact (mul_le_mul_of_nonneg_right hb (by positivity)).trans hh

lemma three_rough {q r m z : ℕ} (hq : q.Prime) (hz : z < q)
    (hr : 1 < r) (hmq : q+1 < m) (hmr : r+1 < m)
    (avoid : ∀ l∈z.primesLE,q%l∉roots (q+r) m l) :
    Rough z.primesLE (m-q) ∧ Rough z.primesLE r ∧ Rough z.primesLE (m-r) := by
  have clean (l : ℕ) (hl : l∈z.primesLE) :
      q%l ≠ (q+r)%l ∧ q%l ≠ m%l ∧ q%l ≠ third (q+r) m l := by
    obtain ⟨hle,hp⟩ := Nat.mem_primesLE.mp hl
    have hne : q%l ≠ 0 := by
      intro h
      have := (hq.dvd_iff_eq hp.ne_one).mp (Nat.dvd_of_mod_eq_zero h)
      omega
    simpa [roots,hne] using avoid l hl
  refine ⟨⟨by omega,?_⟩,⟨hr,?_⟩,⟨by omega,?_⟩⟩
  · intro l hl hd
    have h := (Nat.modEq_zero_iff_dvd.mpr hd).add_left q
    rw [Nat.add_sub_of_le (by omega : q≤ m),add_zero] at h
    exact (clean l hl).2.1 h.symm
  · intro l hl hd
    have h := (Nat.modEq_zero_iff_dvd.mpr hd).add_left q
    rw [add_zero] at h
    exact (clean l hl).1 h.symm
  intro l hl hd
  have h := (Nat.modEq_zero_iff_dvd.mpr hd).add_right r
  rw [Nat.sub_add_cancel (by omega : r≤ m),zero_add] at h
  have ht := Nat.mod_lt m (Nat.mem_primesLE.mp hl).2.pos
  apply (clean l hl).2.2
  have he : q+r+(l-m%l) ≡ q [MOD l] := by
    rw [add_assoc]
    have hs := (h.symm.trans (Nat.mod_modEq m l).symm).add_right (l-m%l)
    rw [Nat.add_sub_of_le ht.le] at hs
    simpa using (hs.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl l))).add_left q
  exact (he.symm.trans ((Nat.mod_modEq (q+r) l).symm.add_right (l-m%l)))

end
end Barycenter.BV

-- BVPoint
namespace Barycenter.BV
open Sifting Finset Real Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1024


def few (n : ℕ) : Prop := 1 < n ∧ n.primeFactorsList.length ≤ 390
lemma to_few {z u m : ℕ} (hu : u ≤ m)
    (hm : m < (z+1)^(390+1)) (h : Rough z.primesLE u) :
    few u := by
  have hprod (xs : List ℕ) (hx : ∀ l ∈ xs, z+1 ≤ l) : (z+1)^xs.length ≤ xs.prod := by
    induction xs with
    | nil => simp
    | cons l xs ih =>
      rw [List.length_cons,List.prod_cons,pow_succ']
      exact Nat.mul_le_mul (hx l (by simp)) (ih (fun i hi => hx i (by simp [hi])))
  have low : (z+1)^u.primeFactorsList.length ≤ u := by
    refine (hprod _ ?_).trans_eq (Nat.prod_primeFactorsList (by have := h.1; omega : u ≠ 0))
    intro l hl
    have hh := Nat.prime_of_mem_primeFactorsList hl
    exact lt_of_not_ge (fun hlt => h.2 l (Nat.mem_primesLE.mpr ⟨hlt,hh⟩)
      (Nat.dvd_of_mem_primeFactorsList hl))
  refine ⟨h.1,?_⟩
  have lt : u.primeFactorsList.length < 390+1 := by
    by_contra! hge
    exact (not_le_of_gt hm) ((Nat.pow_le_pow_right (by omega) hge).trans (low.trans hu))
  exact Nat.le_of_lt_succ lt


def partClaim (m y : ℕ) := ∃ q r, q < m ∧ r < m ∧ q ≠ r ∧ Mid m q ∧ q+r=y ∧ q.Prime ∧
  few (m-q) ∧ few r ∧ few (m-r)

lemma geometry {n e p y : ℕ} (hn : 262144 ≤ n) (he : e ≤ 1) (hm : Mid n p)
    (hy : Nat.dist y (4*p+2*e) ≤ 6) :
    ∃ u v : ℕ, n/8 ≤ u ∧ u < v ∧ v ≤ 32*(v-u) ∧
      ∀ q, u < q → q ≤ v → q+1 < 2*n+2*e ∧ q+1 < y ∧ y-q+1 < 2*n+2*e ∧
        q ≠ y-q ∧ Mid (2*n+2*e) q := by
  unfold Mid at hm
  unfold Nat.dist at hy
  by_cases h : y ≤ 2*n+2*e
  · refine ⟨y/2+n/8,y/2+n/4,by omega,by omega,by omega,?_⟩
    intro q hq hv
    unfold Mid
    omega
  refine ⟨y/2-n/4,y/2-n/8,by omega,by omega,by omega,?_⟩
  intro q hq hv
  unfold Mid
  omega

lemma level {n e : ℕ} (hn : 32^390 ≤ n/8) (he : e ≤ 1) :
    ∃ z, 16 ≤ z ∧ z^390 ≤ n/8 ∧ 2*n+2*e < (z+1)^391 := by
  rcases select_level (n/8) 390 (by decide) with h|⟨z,hz,hs,ht⟩
  · exact False.elim (h.not_ge ((Nat.pow_le_pow_left (by decide : 8 ≤ 32) 390).trans hn))
  have hz' : 32 ≤ z := by
    by_contra! h
    exact ht.not_ge ((Nat.pow_le_pow_left h 390).trans hn)
  refine ⟨z,by omega,hs,?_⟩
  rw [show (391:ℕ)=390+1 by rfl,pow_succ]
  have h₀ := Nat.mul_le_mul_left ((z+1)^390) (show 32 ≤ z+1 by omega)
  omega

theorem all_shifts :
    ∀ᶠ n : ℕ in atTop, ∀ e p y : ℕ, e ≤ 1 → Mid n p → Nat.dist y (4*p+2*e) ≤ 6 →
      y%2 = 0 → ((2*n+2*e)%3=0 ∨ y%3=(2*n+2*e)%3) → partClaim (2*n+2*e) y := by
  obtain ⟨U,hU⟩ := eventually_atTop.1 interval_prime
  filter_upwards [eventually_ge_atTop (8*U),eventually_ge_atTop (8*32^390:ℕ),
    eventually_ge_atTop (262144:ℕ)] with n hn hbig hn' e p y he hm hy h₂ h₃
  obtain ⟨z,hz,hs,ht⟩ := level (n:=n) (by omega) he
  obtain ⟨u,v,hu,hv,hv',good⟩ := geometry hn' he hm hy
  let m := 2*n+2*e
  have h := works h₂ (by omega : m%2=0) h₃ u v (z^130) z
  obtain ⟨q,hq,hq',hp,avoid⟩ := hU u (by omega) v z hv hv' hz (hs.trans hu) _ h
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := good q hq hq'
  have hqz := (Nat.le_self_pow (by decide : (390:ℕ) ≠ 0) z).trans hs
  have ha := three_rough (r:=y-q) (z:=z) hp (by omega) (by omega) h₁ h₃
    (by rw [Nat.add_sub_of_le (by omega : q ≤ y)]; exact avoid)
  exact ⟨q,y-q,by omega,by omega,h₄,h₅,by omega,hp,to_few (by omega) ht ha.1,
    to_few (by omega) ht ha.2.1,to_few (by omega) ht ha.2.2⟩

theorem near_two :
    ∀ᶠ n : ℕ in atTop, ∀ e p : ℕ, e ≤ 1 → Mid n p →
      ∃ y, Nat.dist y (4*p+2*e) ≤ 2 ∧ partClaim (2*n+2*e) y := by
  filter_upwards [all_shifts,eventually_ge_atTop (262144:ℕ)] with n h hn e p he hm
  let y := 2*center n e p
  have hd : Nat.dist y (4*p+2*e) ≤ 2 := by
    unfold y center Nat.dist
    unfold Mid at hm
    omega
  refine ⟨y,hd,h e p y he hm (by omega) (by unfold y; omega) ?_⟩
  unfold y center
  unfold Mid at hm
  omega

end
end Barycenter.BV

-- BVMedium
namespace Barycenter.BV
open Sifting Finset Real Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1024

open scoped Topology
def c₀ : ℝ := 1001/1000
def From (a : ℝ) := ∀ b : ℝ, a ≤ b → Chebyshev.theta b ≤ c₀*b

lemma eventually_from : ∀ᶠ a : ℕ in atTop, From a := by
  have h := Chebyshev.tendsto_theta_div_atTop.eventually
    (gt_mem_nhds (show 1 < c₀ by unfold c₀; norm_num))
  obtain ⟨r,hr⟩ := eventually_atTop.mp h
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop r,
    eventually_ge_atTop (1:ℕ)] with a ha h₁ b hb
  have hp : (0:ℝ)<a := by exact_mod_cast h₁
  have h₂ : Chebyshev.theta b / b < c₀ := hr b (ha.trans hb)
  exact ((div_lt_iff₀ (hp.trans_le hb)).mp h₂).le

noncomputable def allowance (a b mass : ℝ) : ℝ :=
  c₀ * (1/log a + log (log b) - log (log a)) +
    (mass-c₀*b)/(b*log b)

lemma advance {a b c mass : ℝ} (hb : 1 < b) (hbc : b ≤ c) (hm : mass ≤ c₀*b) :
    allowance a b mass ≤ allowance a c mass := by
  have hb' : 0 < b := by linarith
  have hc' : 0 < c := by linarith
  have hlb := log_pos hb
  have hl := Real.log_le_log hb' hbc
  have h₁ : (mass-c₀*b)/(b*log b) ≤ (mass-c₀*b)/(c*log c) := by
    rw [div_le_div_iff₀ (by positivity) (by have := log_pos (hb.trans_le hbc); positivity)]
    exact mul_le_mul_of_nonpos_left (mul_le_mul hbc hl hlb.le hc'.le) (sub_nonpos.mpr hm)
  have h₂ := mul_le_mul_of_nonneg_left (log_progress hb hbc) (show 0≤c₀ by unfold c₀; norm_num)
  unfold allowance
  rw [← mul_div_assoc] at h₂
  rw [show (mass-c₀*c)/(c*log c) =
    (mass-c₀*b)/(c*log c) - c₀*(c-b)/(c*log c) by ring]
  linarith

lemma theta_bound (T : Finset ℕ) {b : ℝ} (hb : Chebyshev.theta b ≤ c₀*b)
    (hs : ∀ l ∈ T, Nat.Prime l) (hu : ∀ l ∈ T, (l:ℝ) ≤ b) :
    ∑ l ∈ T, log (l:ℝ) ≤ c₀*b := by
  apply le_trans _ hb
  rw [Chebyshev.theta_eq_sum_primesLE]
  apply sum_le_sum_of_subset_of_nonneg
  · intro l hl
    exact Nat.mem_primesLE.mpr ⟨Nat.le_floor (hu l hl),hs l hl⟩
  · intro l hl _
    exact log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hl).2.one_lt.le)

lemma abel (T : Finset ℕ) {a b : ℝ} (hfrom : From a) (ha : 1 < a) (hab : a ≤ b)
    (hs : ∀ l ∈ T, Nat.Prime l) (hl : ∀ l ∈ T, a ≤ (l:ℝ)) (hu : ∀ l ∈ T, (l:ℝ) ≤ b) :
    ∑ l ∈ T, (1:ℝ)/l ≤ allowance a b (∑ l ∈ T, log (l:ℝ)) := by
  induction T using Finset.induction_on_max generalizing b with
  | empty =>
    simp only [sum_empty]
    refine le_trans ?_ (advance ha hab (show 0 ≤ c₀*a from
      mul_nonneg (show 0≤c₀ by unfold c₀; norm_num) (by linarith)))
    have := log_pos ha
    have : 0 < a := by linarith
    unfold allowance
    field_simp
    linarith
  | insert l T hlt ih =>
    have hn : l ∉ T := fun h => (lt_irrefl _) (hlt l h)
    have h₁ := hl l (mem_insert_self _ _)
    have h₂ := hu l (mem_insert_self _ _)
    have h₃ := ha.trans_le h₁
    have h₄ : ∀ i ∈ insert l T, (i:ℝ) ≤ l := by
      intro i hi
      rcases mem_insert.mp hi with rfl|h
      · exact le_rfl
      exact_mod_cast (hlt i h).le
    specialize ih h₁ (fun i hi => hs i (mem_insert_of_mem hi))
      (fun i hi => hl i (mem_insert_of_mem hi)) (fun i hi => h₄ i (mem_insert_of_mem hi))
    refine le_trans ?_ (advance h₃ h₂ (theta_bound _ (hfrom _ h₁) hs h₄))
    rw [sum_insert hn,sum_insert hn]
    have h₅ : 0 < (l:ℝ) := by linarith
    have h₆ := log_pos h₃
    refine le_trans (add_le_add_right ih _) ?_
    unfold allowance
    apply le_of_eq
    field_simp
    ring

lemma medium {a k : ℕ} (T : Finset ℕ) (ha : 2 ≤ a) (hf : From a) (hl : 1000 ≤ log a)
    (hk : 1 ≤ k) (hs : ∀ l∈T, Nat.Prime l) (low : ∀ l∈T,a ≤ l) (hi : ∀ l∈T,l ≤ a^k) :
    ∑ l∈T,(1:ℝ)/l ≤ c₀*(1/1000 + log k) := by
  let b := ((a^k:ℕ):ℝ)
  have h₁ : (1:ℝ)<a := by exact_mod_cast ha
  have h₂ : (a:ℝ) ≤ b := by unfold b; exact_mod_cast Nat.le_self_pow (by omega : k ≠ 0) a
  have h₃ : ∀ l∈T,(l:ℝ) ≤ b := fun l h => by unfold b; exact_mod_cast hi l h
  have hh := abel T hf h₁ h₂ hs (fun l h => by exact_mod_cast low l h) h₃
  have ht := theta_bound T (hf b h₂) hs h₃
  have hp := Real.log_pos (h₁.trans_le h₂)
  have hbp : 0 < b := by linarith
  have hr := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (mul_nonneg hbp.le hp.le)
  have he : log (log b) = log k + log (log a) := by
    unfold b
    rw [Nat.cast_pow,Real.log_pow,Real.log_mul (by positivity) (Real.log_pos h₁).ne']
  have hw : 1/log a ≤ 1/1000 := one_div_le_one_div_of_le (by norm_num) hl
  unfold allowance at hh
  unfold c₀ at hh ⊢
  unfold c₀ at hr
  linarith

lemma log49 : log 49 ≤ 3896/1000 := by
  have h := Real.log_le_log (by norm_num : (0:ℝ)<49^100)
    (by norm_num : (49:ℝ)^100 ≤ 2^562)
  rw [Real.log_pow,Real.log_pow] at h
  push_cast at h
  linarith [Real.log_two_lt_d9]

end
end Barycenter.BV

-- BVSharp
namespace Barycenter.BV
open Sifting Finset Real Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1024

def sharp (X : Data) (S : Finset ℕ) := Valid X S ∧
  ∀ l∈S, 10000 < l → rate X l ≤ 1001/1000*(1/(l:ℝ))

lemma rate_prime {X : Data} {l : ℕ} (hp : Nat.Prime l)
    (hc : (X.B l).card ≤ 1) (hl : 10000 < l) :
    rate X l ≤ 1001/1000*(1/(l:ℝ)) := by
  have h₁ : (10000:ℝ)<l := by exact_mod_cast hl
  have h₂ : (l.totient:ℝ) = (l:ℝ)-1 := by rw [Nat.totient_prime hp,Nat.cast_sub hp.pos,Nat.cast_one]
  have h₃ : ((X.B l).card:ℝ) ≤ 1 := by exact_mod_cast hc
  rw [rate,h₂,← mul_div_assoc,mul_one,div_le_div_iff₀ (by linarith) (by linarith)]
  linarith [mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg (α:=ℝ) l)]

lemma at_base {X : Data} {S : Finset ℕ} (h : Ready X) (ok : Valid X S)
    {w : ℕ} (hw : 1 ≤ w) (lo : ∀ l∈S, l≤w) : Strong X S (w^w) 1 := by
  have hc : S.card ≤ w := by
    have sub : S ⊆ Icc 1 w := fun i h => mem_Icc.mpr ⟨(ok i h).1.pos,lo i h⟩
    simpa [Nat.card_Icc] using card_le_card sub
  have hu : ∏ l∈S,l ≤ w^w := by
    refine le_trans (prod_le_prod₀ (fun i _ => Nat.zero_le i) lo) ?_
    rw [prod_const]
    exact Nat.pow_le_pow_right hw hc
  intro k d r hd hr co hs
  rw [one_pow,mul_one] at hs
  exact (mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (short_exact X h ok d r hd hr co ((Nat.mul_le_mul_left d hu).trans hs))).trans (positive X h ok d)

lemma sharper {X : Data} {w : ℕ} (hf : From w) (hw : 10000 ≤ w) (hL : 1000 ≤ log w)
    (h : Ready X) (z : ℕ) (S : Finset ℕ) (hz : w ≤ z) (ok : sharp X S)
    (hi : ∀ l∈S,l ≤ z) : Strong X S (w^w*z^16) (z^2) := by
  induction z using Nat.strong_induction_on generalizing S with
  | ind z ih =>
    have hz₀ : 0 < z := by omega
    have hsq : z.sqrt ^ 2 ≤ z := by rw [sq]; exact Nat.sqrt_le z
    let P := S.filter (fun l => l ≤ max w z.sqrt)
    let T := S \ P
    have hP : P ⊆ S := filter_subset _ _
    have hT : T ⊆ S := sdiff_subset
    have eq : P ∪ T = S := union_sdiff_of_subset hP
    have ht (l : ℕ) (hl : l ∈ T) : max w z.sqrt < l := by
      have hh := (mem_sdiff.mp hl)
      exact lt_of_not_ge (fun h => hh.2 (mem_filter.mpr ⟨hh.1,h⟩))

    have ih' : Strong X P (w^w*z^8) z := by
      have htop : ∀ l ∈ P, l ≤ max w z.sqrt := fun l h => (mem_filter.mp h).2
      have hgood : Valid X P := fun l h => ok.1 l (hP h)
      by_cases sh : z.sqrt ≤ w
      · simp only [max_eq_left sh] at htop
        exact degrade X (at_base h hgood (by omega : 1 ≤ w) htop)
          (Nat.le_mul_of_pos_right _ (by positivity)) (by omega)
      simp only [max_eq_right (not_le.mp sh).le] at htop
      have h₀ := ih z.sqrt (Nat.sqrt_lt_self (by omega)) P (by omega)
        ⟨hgood,fun i hi => ok.2 i (hP hi)⟩ htop
      exact degrade X h₀ (by rw [show 16=2*8 by decide,pow_mul]; gcongr) hsq
    let a := max w z.sqrt + 1
    have ha : w ≤ a := by unfold a; omega
    have ha' : z ≤ a^2 := by
      rw [sq]
      exact (Nat.sqrt_lt.mp (show z.sqrt < a by unfold a; omega)).le
    have hf' : From a := fun b h => hf b ((by exact_mod_cast ha : (w:ℝ)≤a).trans h)
    have hL' : 1000 ≤ log a := hL.trans (Real.log_le_log (by positivity) (by exact_mod_cast ha))
    have hs := medium (a:=a) (k:=2) T (by omega) hf' hL' (by decide)
      (fun i h => (ok.1 i (hT h)).1) ht (fun i h => (hi i (hT h)).trans ha')
    have h₄ (i : ℕ) (h : i ∈ T) := ok.2 i (hT h) (by have := ht i h; omega)
    have light : ∑ i∈T, rate X i ≤ 7/10 := by
      refine (sum_le_sum h₄).trans ?_
      rw [← mul_sum]
      unfold c₀ at hs
      linarith [Real.log_two_lt_d9]
    have tiny (i : ℕ) (h : i∈T) : rate X i ≤ 1/16 := by
      have h₁ : (10000:ℝ)< i := by exact_mod_cast (show 10000< i by have := ht i h; omega)
      refine (h₄ i h).trans ?_
      rw [← mul_div_assoc,mul_one,div_le_iff₀ (by linarith : 0<(i:ℝ))]
      linarith
    have hb := block X (K:=4) h ih' (show Valid X (P ∪ T) by rw [eq]; exact ok.1)
      disjoint_sdiff (by omega : 0 < z) (by omega) (fun i h => hi i (hT h))
      (toll X tiny (by push_cast; linarith))
    rw [eq,← sq z,← pow_mul,mul_assoc,← pow_add] at hb
    exact hb

end
end Barycenter.BV

-- BVWide
namespace Barycenter.BV
open Sifting Finset Real Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1024

open AnalyticNumberTheory.PrimeDistribution
lemma widest (B : ℝ) :
    ∀ᶠ x : ℕ in atTop, ∀ D : ℕ, D^145 ≤ x →
      ((D^72:ℕ):ℝ) ≤ (x:ℝ)^(1/2:ℝ)/(log x)^B := by
  have hc := tendsto_natCast_atTop_atTop (R:=ℝ)
  have h := (isLittleO_log_rpow_rpow_atTop B (by norm_num : (0:ℝ)<(1/2)/145)).tendsto_div_nhds_zero
  filter_upwards [hc.eventually (h.eventually (gt_mem_nhds zero_lt_one)),
    eventually_ge_atTop (2:ℕ)] with x hh hx D hD
  have hx' : (1:ℝ)<x := by exact_mod_cast hx
  have hl : 0 < log x := log_pos hx'
  change (log x)^B / (x:ℝ)^((1/2)/145:ℝ) < 1 at hh
  rw [div_lt_one (by positivity)] at hh
  have hu : ((D^72:ℕ):ℝ) ≤ (x:ℝ)^(72/145:ℝ) := by
    apply le_of_pow_le_pow_left₀ (by decide : (145:ℕ)≠0) (by positivity)
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
    rw [pow_right_comm]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hD : (D:ℝ)^145 ≤ x) 72
  rw [le_div_iff₀ (by positivity)]
  refine (mul_le_mul hu hh.le (by positivity) (by positivity)).trans_eq ?_
  rw [← Real.rpow_add (by positivity)]
  norm_num

theorem wide_error :
    ∀ᶠ x : ℕ in atTop, ∀ z : ℕ, 1 ≤ z → z^145 ≤ x →
      errsum x (z^72) (z^49) * (log x)^6 ≤ x := by
  obtain ⟨B,C,hC,h⟩ := bombieriVinogradov_theta (47:ℝ)
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [widest B,hg.eventually_ge_atTop 1,hg.eventually_ge_atTop (4*C*exp 544),
    eventually_ge_atTop (16:ℕ)] with x h₀ hl he hx z hd hD
  change 1 ≤ log x at hl
  change 4*C*exp 544 ≤ log x at he
  have hp : 0 < log x := by linarith
  have hd₀ : 1 ≤ z^72 := Nat.one_le_pow _ _ hd
  have hb := h (by exact_mod_cast (show 2 ≤ x by omega)) (by exact_mod_cast hd₀) (h₀ z hD)
  rw [Nat.floor_natCast,show (47:ℝ)=((47:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hb
  have hd' : z^72 ≤ x := (Nat.pow_le_pow_right hd (by decide : 72 ≤ 145)).trans hD
  have hz : z^49 ≤ x := (Nat.pow_le_pow_right hd (by decide : 49 ≤ 145)).trans hD
  have hc := (cs hx hl hz hd').trans (mul_le_mul_of_nonneg_right hb (by positivity))
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (by positivity)
  rw [mul_pow]
  refine le_trans (mul_le_mul_of_nonneg_right hc (sq_nonneg _)) ?_
  have h₁ := he.trans (show log x ≤ (log x)^2 by nlinarith)
  field_simp
  linarith [mul_le_mul_of_nonneg_left h₁ (sq_nonneg (x:ℝ))]


lemma adjusted :
    ∀ᶠ x : ℕ in atTop, ∀ z : ℕ, 16 ≤ z → z^145 ≤ x →
      10^8*(cap*(log z)^4) * errsum x (z^72) (z^49) ≤ x := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [wide_error,hg.eventually_ge_atTop (10^8*cap)] with x he hh z hl hs
  have hc := cap_pos
  change 10^8*cap ≤ log x at hh
  have hz := (Nat.le_self_pow (by decide : (145:ℕ)≠0) z).trans hs
  have hl' : (1:ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
  have h₀ : 0 ≤ log z := Real.log_nonneg hl'
  have h₁ : log z ≤ log x := Real.log_le_log (by linarith) (by exact_mod_cast hz)
  have h₂ : 10^8*cap ≤ (log x)^2 := hh.trans (by nlinarith)
  have h₃ : 10^8*(cap*(log z)^4) ≤ (log x)^6 := by
    rw [← mul_assoc,show (6:ℕ)=2+4 by rfl,pow_add]
    exact mul_le_mul h₂ (pow_le_pow_left₀ h₀ h₁ _) (by positivity) (by positivity)
  have hp : 0 ≤ errsum x (z^72) (z^49) := sum_nonneg fun i _ => mul_nonneg (by positivity) (cut_pos _ _ _)
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left h₃ hp).trans (he z (by omega) hs)

end
end Barycenter.BV

-- BVSweep
namespace Barycenter.BV
open Sifting Finset Real Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1024

def mediumSet (z : ℕ) := (z^49).primesLE \ z.primesLE
def stock (X : Data) (z : ℕ) := Pool X.N 1 0 X.B z.primesLE
def onRoot (X : Data) (z d : ℕ) := ∑ i ∈ stock X z with i%d ∈ X.B d, X.f i
def mass0 (X : Data) (z : ℕ) := base X z.primesLE 1

lemma mid_info {z l : ℕ} (hl : l∈mediumSet z) :
    Nat.Prime l ∧ z<l ∧ l ≤ z^49 := by
  obtain ⟨h,h'⟩ := mem_sdiff.mp hl
  obtain ⟨h,hp⟩ := Nat.mem_primesLE.mp h
  exact ⟨hp,lt_of_not_ge (fun he => h' (Nat.mem_primesLE.mpr ⟨he,hp⟩)),h⟩

lemma mid_sub {z : ℕ} (_hz : 1 ≤ z) : z.primesLE ⊆ (z^49).primesLE := by
  intro l hl
  obtain ⟨h,hp⟩ := Nat.mem_primesLE.mp hl
  exact Nat.mem_primesLE.mpr ⟨h.trans (Nat.le_self_pow (by decide : (49:ℕ) ≠ 0) z),hp⟩

lemma rem_sum {X : Data} (h : Ready X) (S T : Finset ℕ) (dis : Disjoint S T) :
    (∑ l∈T, 4*remain X S l) ≤ remain X (S∪T) 1 := by
  induction T using Finset.induction_on with
  | empty => simpa using remain_pos X h S 1
  | @insert l T hl ih =>
    have hn : l ∉ S∪T := by
      intro hh
      exact (mem_union.mp hh).elim (fun hs => disjoint_left.mp dis hs (mem_insert_self _ _)) hl
    rw [sum_insert hl,union_insert,remain_add X hn,one_mul,add_comm (4*_)]
    exact add_le_add (ih (dis.mono_right (subset_insert _ _)))
      (mul_le_mul_of_nonneg_left (remain_mono X h subset_union_left l) (by norm_num))

structure Fits (X : Data) (z : ℕ) : Prop where
  ready : Ready X
  size : 10000 ≤ z
  level : z^72 ≤ X.D
  live : 0 < mass0 X z
  good : sharp X (z^49).primesLE
  control : Strong X z.primesLE (z^17) (z^2)
  error : 10000*remain X (z^49).primesLE 1 ≤ mass0 X z
  pnt : From z
  logLarge : 1000 ≤ log z

lemma onRoot_bound {X : Data} {z l : ℕ} (h : Fits X z) (hl : l∈mediumSet z) :
    onRoot X z l ≤ (65/64*mass0 X z)*rate X l + 4*remain X z.primesLE l := by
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
  have hd : 1*l*z^17*(z^2)^3 ≤ X.D := by
    rw [one_mul]
    refine le_trans ?_ h.level
    calc
      _ ≤ z^49*z^17*(z^2)^3 := by gcongr
      _ = _ := by rw [← pow_add,← pow_mul,← pow_add]
  have hh (b : ℕ) (hb : b∈X.B l) :
      actual X z.primesLE (1*l) (join 1 l 0 b co) ≤
      (65/64)*base X z.primesLE (1*l)+remain X z.primesLE (1*l) := by
    have hh := h.control 3 (1*l) _ (by omega) (join_prime co (by decide : Nat.Coprime 0 1) (hv.2.1 b hb).2) hc hd
    have := le_abs_self (dif X z.primesLE (1*l) (join 1 l 0 b co))
    unfold dif at hh this
    linarith
  have hsum := sum_le_sum hh
  rw [he]
  rw [sum_const,nsmul_eq_mul,mul_add] at hsum
  refine hsum.trans (add_le_add ?_ ?_)
  · rw [mul_left_comm,base_mul X co]
    unfold mass0
    exact le_of_eq (by ring)
  rw [one_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hv.2.2.1) (remain_pos X h.ready _ _)

lemma middle_sum {X : Data} {z : ℕ} (h : Fits X z) :
    (∑ l∈mediumSet z, onRoot X z l) ≤ 3975/1000 * mass0 X z := by
  have hz := h.size
  have hu := medium (a:=z) (k:=49) (mediumSet z) (by omega) h.pnt h.logLarge (by decide)
    (fun _ hi => (mid_info hi).1) (fun _ hi => (mid_info hi).2.1.le) (fun _ hi => (mid_info hi).2.2)
  have hf := sum_le_sum (s:=mediumSet z) fun i hi => h.good.2 i (mem_sdiff.mp hi).1
    (by have := (mid_info hi).2.1; omega)
  rw [← mul_sum] at hf
  unfold c₀ at hu
  have hd : ∑ i∈mediumSet z, rate X i ≤ 391/100 := by linarith [log49]
  have he := rem_sum h.ready z.primesLE (mediumSet z) disjoint_sdiff
  rw [show z.primesLE ∪ mediumSet z = (z^49).primesLE from union_sdiff_of_subset (mid_sub (by omega))] at he
  refine (sum_le_sum (fun i hi => onRoot_bound h hi)).trans ?_
  rw [sum_add_distrib,← mul_sum]
  linarith [h.error,mul_le_mul_of_nonneg_left hd h.live.le,h.live]

end
end Barycenter.BV

-- BVSquare
namespace Barycenter.BV
open Sifting Finset Real Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1024

lemma square_one {u v D z d : ℕ} {B : ℕ → Finset ℕ} (hd : 0 < d) (hv : d ≤ v)
    (hc : (B d).card ≤ 3) :
    onRoot (system u v D B) z d ≤ (9*v*log v) * (1/(d:ℝ)) := by
  have hv' : (1:ℝ) ≤ v := by exact_mod_cast hd.trans_le hv
  have hL := Real.log_nonneg hv'
  let X := system u v D B
  have hh (b : ℕ) (_ : b ∈ B d) :
      (∑ i ∈ stock X z with i%d=b, X.f i) ≤ (3*v/d)*log v := by
    change (∑ i ∈ stock X z with i%d=b, if u < i ∧ i.Prime then log i else 0) ≤ _
    rw [← sum_filter]
    let A := ((stock X z).filter fun i => i%d=b).filter fun i => u < i ∧ i.Prime
    have sub : A ⊆ loc v d b := by
      intro i hi
      obtain ⟨hi,hlo,hp⟩ := mem_filter.mp hi
      obtain ⟨hi,he⟩ := mem_filter.mp hi
      have hi' : i < v+1 := mem_range.mp (mem_filter.mp hi).1
      have hc' : i ≡ b [MOD d] := by rw [← he]; exact (Nat.mod_modEq _ _).symm
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos,by omega⟩,hp,hc'⟩
    refine le_trans (sum_le_sum (g:=fun _ => log v) ?_) ?_
    · intro i hi
      have he := mem_Icc.mp (mem_filter.mp (sub hi)).1
      exact Real.log_le_log (by exact_mod_cast he.1) (by exact_mod_cast he.2)
    rw [sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ hL
    exact le_trans (by exact_mod_cast card_le_card sub) (loc_size hd hv b)
  have hs := sum_le_sum hh
  rw [sum_fiberwise_eq_sum_filter,sum_const,nsmul_eq_mul] at hs
  refine hs.trans ?_
  refine (mul_le_mul_of_nonneg_right (by exact_mod_cast hc : ((B d).card:ℝ) ≤ 3)
    (by positivity : 0 ≤ (3*v/d)*log v)).trans_eq ?_
  ring

lemma square_all {u v D z : ℕ} {B : ℕ → Finset ℕ} (hz : 10000 ≤ z) (hv : z^145 ≤ v)
    (hc : ∀ d, (B d).card ≤ 3) :
    ∑ l∈mediumSet z, onRoot (system u v D B) z (l*l) ≤ 9*v*log v*(1/(z:ℝ)) := by
  let a := 2*(z/2)
  have he : a%2=0 := by unfold a; omega
  have ha : 14 ≤ a := by unfold a; omega
  have hb : z ≤ 2*a := by unfold a; omega
  have hs := square_sum (mediumSet z) ha he (fun _ h => (mid_info h).1)
    (fun i h => by have := (mid_info h).2.1; unfold a; omega)
  rw [← Rat.cast_le (K:=ℝ)] at hs
  push_cast at hs
  have ht := hs.trans (one_div_le_one_div_of_le (by positivity : 0 < (z:ℝ)) (by exact_mod_cast hb))
  have hh (i : ℕ) (hi : i∈mediumSet z) : i*i ≤ v := by
    have hh := (mid_info hi).2.2
    refine (Nat.mul_le_mul hh hh).trans ?_
    rw [← pow_add]
    exact (Nat.pow_le_pow_right (by omega) (by decide : 49+49 ≤ 145)).trans hv
  have hL := Real.log_nonneg (by exact_mod_cast (show 1≤v from le_trans (Nat.one_le_pow _ _ (by omega)) hv) : (1:ℝ) ≤ v)
  have hv' := sum_le_sum (s:=mediumSet z) fun i hi =>
    square_one (u:=u) (D:=D) (z:=z) (Nat.mul_pos (mid_info hi).1.pos (mid_info hi).1.pos)
      (hh i hi) (hc _)
  simp only [Nat.cast_mul,← mul_sum] at hv'
  exact hv'.trans (mul_le_mul_of_nonneg_left ht (by positivity))

lemma scales :
    ∀ᶠ z : ℕ in atTop, 10^10 * cap * (log z)^5 ≤ (z:ℝ) := by
  have h := (isLittleO_log_rpow_rpow_atTop (5:ℝ) zero_lt_one).tendsto_div_nhds_zero
  have h₀ := ((tendsto_const_nhds (x:=10^10*cap)).mul h).eventually
    (gt_mem_nhds (by simp : 10^10*cap*0<1))
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually h₀,eventually_ge_atTop (1:ℕ)] with z h₁ hz
  change 10^10*cap*((log z)^(5:ℝ)/(z:ℝ)^(1:ℝ))<1 at h₁
  rw [Real.rpow_one,show (5:ℝ)=((5:ℕ):ℝ) by norm_num,Real.rpow_natCast,
    ← mul_div_assoc,div_lt_one (by positivity)] at h₁
  exact h₁.le

end
end Barycenter.BV

-- BVFit
namespace Barycenter.BV
open Sifting Finset Real Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1024

def simple (B : ℕ → Finset ℕ) := ∀ d,(B d).card ≤ 1
def model (u v z : ℕ) (B : ℕ → Finset ℕ) := system u v (z^72) B

lemma controls :
    ∀ᶠ z : ℕ in atTop, ∀ X : Data, Ready X → sharp X z.primesLE →
      Strong X z.primesLE (z^17) (z^2) := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨w,hw,hf,hl⟩ := ((eventually_ge_atTop (10000:ℕ)).and
    (eventually_from.and (hg.eventually_ge_atTop 1000))).exists
  filter_upwards [eventually_ge_atTop (w^w),eventually_ge_atTop w] with z hz hh X h ok
  have h₀ := sharper hf hw hl h z _ hh ok (fun _ hi => (Nat.mem_primesLE.mp hi).1)
  refine degrade X h₀ ?_ le_rfl
  rw [show (17:ℕ)=16+1 by decide,pow_succ' z 16]
  exact Nat.mul_le_mul_right _ hz

lemma loss {v z : ℕ} {X : Data} (hz : 10000 ≤ z) (hm : 0 < mass0 X z)
    (hh : (v:ℝ) ≤ 32*(cap*(log z)^4 * mass0 X z))
    (hsc : 10^10*cap*(log z)^5 ≤ (z:ℝ)) (hv : z^145 ≤ v) (hu : v ≤ z^147) :
    9*v*log v*(1/(z:ℝ)) ≤ mass0 X z/10000 := by
  have hv' : 0 < v := lt_of_lt_of_le (by positivity) hv
  have hl := Real.log_le_log (by positivity : 0<(v:ℝ)) (by exact_mod_cast hu : (v:ℝ) ≤ (z:ℝ)^147)
  rw [Real.log_pow,Nat.cast_ofNat] at hl
  have hL : 0 ≤ log v := Real.log_nonneg (by exact_mod_cast hv')
  have hc : 0 < cap := by linarith [cap_pos]
  have h₀ := mul_le_mul hh hl hL (by positivity)
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith [mul_le_mul_of_nonneg_right hsc hm.le,show 0 ≤ (z:ℝ)*mass0 X z by positivity]

theorem fits :
    ∀ᶠ z : ℕ in atTop, ∀ u v : ℕ, z^145 ≤ u → u < v → v ≤ 32*(v-u) → v ≤ z^147 →
      ∀ B, simple B → Mild (model u v z B) (z^49).primesLE →
        Fits (model u v z B) z ∧
        ∑ l∈mediumSet z, onRoot (model u v z B) z (l*l) ≤ mass0 (model u v z B) z/10000 := by
  obtain ⟨a,ha⟩ := eventually_atTop.mp adjusted
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [controls,scales,eventually_from,eventually_ge_atTop (10000:ℕ),
    hg.eventually_ge_atTop 1000,eventually_ge_atTop a] with z h₀ hsc hf hz hl h₁ u v hs hv len hu B hc ok
  let X := model u v z B
  let C := cap*(log z)^4
  have sub := mid_sub (show 1 ≤ z by omega)
  have h : Ready X := input hv.le _ _
  have hk : sharp X (z^49).primesLE := ⟨ok.1,fun i hi => rate_prime (ok.1 i hi).1 (hc i)⟩
  have hk' : sharp X z.primesLE := ⟨fun i hi => hk.1 i (sub hi),fun i hi => hk.2 i (sub hi)⟩
  have hm : (v:ℝ)-u ≤ C * mass0 X z := floor_mass h (by omega : 16 ≤ z)
    ⟨hk'.1,fun i hi => ok.2 i (sub hi)⟩
  have hu' : a ≤ u := h₁.trans ((Nat.le_self_pow (by decide : (145:ℕ)≠0) z).trans hs)
  have h₂ := ha u hu' z (by omega) hs
  have h₃ := ha v (hu'.trans hv.le) z (by omega) (hs.trans hv.le)
  have h₄ : 10^8*C*remain X (z^49).primesLE 1 ≤ (v:ℝ)+u := by
    unfold X C model
    rw [rem_eq,mul_add]
    exact add_le_add h₃ h₂
  have h₅ : (v:ℝ) ≤ 32*((v:ℝ)-u) := by
    have : (v:ℝ)+32*u ≤ 32*v := by exact_mod_cast (show v+32*u ≤ 32*v by omega)
    linarith
  have hv' : (u:ℝ)<v := by exact_mod_cast hv
  have hpos : 0 < C := by
    have : 0 < cap := by linarith [cap_pos]
    have : 0 < log z := Real.log_pos (by exact_mod_cast (show 1<z by omega))
    unfold C
    positivity
  have hm' : 0 < mass0 X z := pos_of_mul_pos_right (by linarith : 0 < C*mass0 X z) hpos.le
  have er : 10000*remain X (z^49).primesLE 1 ≤ mass0 X z := by
    apply le_of_mul_le_mul_left _ hpos
    linarith
  refine ⟨⟨h,hz,le_rfl,hm',hk,h₀ X h hk',er,hf,hl⟩,?_⟩
  exact (square_all hz (hs.trans hv.le) (fun d => (hc d).trans (by decide))).trans
    (loss hz hm' (h₅.trans (mul_le_mul_of_nonneg_left hm (by norm_num))) hsc (hs.trans hv.le) hu)

end
end Barycenter.BV

-- BVPick
namespace Barycenter.BV
open Sifting Finset Real Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1024

def marks (B : ℕ → Finset ℕ) (z i : ℕ) (g : ℕ → ℕ) :=
  (mediumSet z).filter fun l => i%(g l) ∈ B (g l)

lemma swap (X : Data) (z : ℕ) (g : ℕ → ℕ) :
    (∑ i ∈ stock X z, (marks X.B z i g).card * X.f i) =
    ∑ l∈mediumSet z, onRoot X z (g l) := by
  simp only [onRoot,sum_filter]
  rw [sum_comm (s:=mediumSet z)]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  rfl

lemma mass_lower {X : Data} {z : ℕ} (h : Fits X z) :
    999/1000*mass0 X z ≤ ∑ i∈stock X z, X.f i := by
  have hz := h.size
  have hs : 1*z^17*(z^2)^6 ≤ X.D := by
    rw [one_mul,← pow_mul,← pow_add]
    exact (Nat.pow_le_pow_right (by omega) (by decide : 17+2*6≤72)).trans h.level
  have ht := h.control 6 1 0 (by decide) (by decide) (fun _ _ => Nat.coprime_one_left _) hs
  have hr := remain_mono X h.ready (mid_sub (by omega : 1≤z)) 1
  have ha := neg_le_abs (dif X z.primesLE 1 0)
  have he := h.error
  have hp := h.live
  change _ ≤ actual X z.primesLE 1 0
  unfold dif at ha ht
  unfold mass0 at he hp ⊢
  linarith

-- BVTally
lemma list_partition (xs : List ℕ) (Y : ℕ) :
    (xs.filter (fun v => decide (v ≤ Y))).length +
    (xs.filter (fun v => decide (Y < v))).length = xs.length := by
  induction xs with
  | nil => simp
  | cons v xs ih =>
    by_cases h : v ≤ Y
    · simp [h,not_lt.mpr h]; omega
    · simp [h,not_le.mp h]; omega

lemma tally5 {B : ℕ → Finset ℕ} {u x z : ℕ}
    (hz : 1 ≤ z) (hu : 1 < u) (ht : u < z^147)
    (miss : ∀ l ∈ z.primesLE, x%l ∉ B l)
    (few : (marks B z x id).card ≤ 3)
    (sqfree : ∀ l ∈ mediumSet z, x%(l*l) ∉ B (l*l))
    (detect : ∀ d : ℕ, 1 < d → d ≤ z^98 → d ∣ u → x%d ∈ B d) :
    u.primeFactorsList.length ≤ 5 := by
  let Y := z^49
  let xs := u.primeFactorsList
  let sm := xs.filter (fun v => decide (v ≤ Y))
  let lg := xs.filter (fun v => decide (Y < v))
  have split : sm.length+lg.length = u.primeFactorsList.length := list_partition xs Y
  have hs : Y ≤ z^98 := Nat.pow_le_pow_right hz (by decide : 49 ≤ 98)
  have hband (l : ℕ) (hl : l ∈ sm) : l ∈ mediumSet z := by
    obtain ⟨hl,hle⟩ := List.mem_filter.mp hl
    have hp := Nat.prime_of_mem_primeFactorsList hl
    exact mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨of_decide_eq_true hle,hp⟩,fun h =>
      miss l h (detect l hp.one_lt ((of_decide_eq_true hle).trans hs) (Nat.dvd_of_mem_primeFactorsList hl))⟩
  have nd : sm.Nodup := by
    rw [List.nodup_iff_count_le_one]
    intro l
    by_cases h : l ∈ sm
    · have hp := Nat.prime_of_mem_primeFactorsList (List.mem_filter.mp h).1
      have hh := List.Sublist.count_le l (show sm.Sublist xs from List.filter_sublist)
      unfold xs at hh
      rw [Nat.primeFactorsList_count_eq] at hh
      by_contra! hbig
      have hdiv := (hp.pow_dvd_iff_le_factorization (by omega : u ≠ 0)).mpr
        (show 2 ≤ u.factorization l by omega)
      rw [sq] at hdiv
      have hm := (mid_info (hband l h)).2.2
      have hsq : l*l ≤ z^98 := by
        exact (Nat.mul_le_mul hm hm).trans_eq (by rw [← pow_add])
      have h₁ : 1 < l*l := by nlinarith [hp.two_le]
      exact sqfree l (hband l h) (detect (l*l) h₁ hsq hdiv)
    rw [List.count_eq_zero_of_not_mem h]; decide
  have sub : sm.toFinset ⊆ marks B z x id := by
    intro l h
    have hl := List.mem_toFinset.mp h
    have hi := (List.mem_filter.mp hl).1
    exact mem_filter.mpr ⟨hband l hl,detect l (Nat.prime_of_mem_primeFactorsList hi).one_lt
      ((mid_info (hband l hl)).2.2.trans hs) (Nat.dvd_of_mem_primeFactorsList hi)⟩
  have hc : sm.length ≤ 3 := by
    rw [← List.toFinset_card_of_nodup nd]
    exact (card_le_card sub).trans few
  have big (ys : List ℕ) (hy : ∀ l ∈ ys, Y ≤ l) : Y^ys.length ≤ ys.prod := by
    induction ys with
    | nil => simp
    | cons l ys ih =>
      rw [List.length_cons,List.prod_cons,pow_succ']
      exact Nat.mul_le_mul (hy l (by simp)) (ih (fun i hi => hy i (by simp [hi])))
  have hprod : Y^lg.length ≤ u := by
    refine le_trans (big _ (fun i hi => le_of_lt (of_decide_eq_true (List.mem_filter.mp hi).2))) ?_
    have h := (show lg.Sublist xs from List.filter_sublist).prod_dvd_prod
    unfold xs at h
    rw [Nat.prod_primeFactorsList (by omega)] at h
    exact Nat.le_of_dvd (by omega) h
  have hl : lg.length < 3 := by
    by_contra! hh
    have h := (Nat.pow_le_pow_right (by unfold Y; positivity : 0 < Y) hh).trans hprod
    unfold Y at h
    rw [← pow_mul] at h
    exact (not_le_of_gt ht) h
  omega






#print axioms AnalyticNumberTheory.PrimeDistribution.bombieriVinogradov_theta
#print axioms fits
#print axioms middle_sum
#print axioms mass_lower
#print axioms tally5
end
end Barycenter.BV
