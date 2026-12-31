import DivisorBand
import TwinDouble
/- Apply the simultaneous long-band theorem with u = gcd(n, modulus k).
   The row-dependent divisor term cancels, leaving a uniform slot count. -/
namespace GN53.Slots
open Finset Filter Packets
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000

def squared (k : ℕ) := max (height k) (height k^2 / 4)
def richDepth (k : ℕ) := longer k (squared k)
def richMiss (k : ℕ) := misses k (richDepth k) (fun _ => True)

theorem rich_cost {k n : ℕ} (hk : 2200 ≤ k) :
    1 ≤ squared k ∧ squared k ≤ height k^2 ∧
    (admiss n (modulus k)).card * squared k * (overlap k n).totient ≤ 4*k*overlap k n := by
  have h1 := Nat.le_log_of_pow_le (by decide : 1<2) (show 2^4 ≤ k by omega)
  have h2 := Nat.le_log_of_pow_le (by decide : 1<2) (show 2^2 ≤ Nat.log 2 k by omega)
  have hh : 1 ≤ height k := by unfold height; omega
  obtain ⟨_,_,hs⟩ := credit_bounds hk n
  have hl := (Nat.mul_le_mul_left (admiss n (modulus k)).card
    (show height k ≤ credit k n from le_max_left _ _)).trans hs
  unfold squared
  refine ⟨le_max_of_le_left hh,max_le (Nat.le_self_pow (by decide) _) (Nat.div_le_self _ _),?_⟩
  rw [mul_max_of_nonneg _ _ (Nat.zero_le _),max_mul_of_nonneg _ _ (Nat.zero_le _)]
  refine max_le (Nat.mul_le_mul hl (Nat.totient_le _)) ?_
  unfold overlap
  have h3 := Nat.mul_le_mul_right ((admiss n (modulus k)).card*(n.gcd (modulus k)).totient)
    (Nat.div_mul_le_self (height k^2) 4)
  linarith only [h3,collision_count hk n]

lemma rich_pool {k n : ℕ} {A : Finset ℕ} (hk : 2200 ≤ k) (hn : 2^k ≤ n)
    (hA : ∀ p ∈ A, 4*len k < p ∧ p ≤ 5*len k+1 ∧ p.Prime ∧ (n-p).Prime)
    (hmass : len k * overlap k n ≤ 49*(k+1)^2*A.card*(overlap k n).totient) :
    Unified k (richDepth k) (modulus k) A := by
  obtain ⟨hq,hmax,hs⟩ := rich_cost (n:=n) hk
  obtain ⟨hl,hu,_⟩ := longer_bounds hk hq hmax
  obtain ⟨hm,hm',_⟩ := sparse_units hk
  obtain ⟨hD,hN,_⟩ := sizes hk
  have h16 := Nat.mul_le_mul_right (len k) (show 16≤16*(k+1) by omega)
  have hp : ∀ x ∈ A, GoodPair n (modulus k) x := by
    intro x hx
    obtain ⟨hf,ht,hx',hq'⟩ := hA x hx
    refine ⟨hx',by omega,by omega,?_⟩
    intro l hi hd
    obtain ⟨hl',hd',_⟩ := Nat.mem_primeFactors.mp hi
    have he := (hq'.eq_one_or_self_of_dvd _ hd).resolve_left hl'.ne_one
    have := Nat.le_of_dvd (by omega : 0 < modulus k) hd'
    omega
  have hw : 0 < overlap k n := Nat.gcd_pos_of_pos_right _ (by omega)
  have hc : 0 < A.card := by
    by_contra! hx
    rw [show A.card = 0 by omega,mul_zero,zero_mul] at hmass
    exact hmass.not_gt (Nat.mul_pos (by omega) hw)
  have hs' : 1*(admiss n (modulus k)).card * squared k * len k ≤
      256*k*(k+1)^2*A.card := by
    apply le_of_mul_le_mul_right _ hw
    have h1 := Nat.mul_le_mul_left ((admiss n (modulus k)).card * squared k) hmass
    have h2 := Nat.mul_le_mul_right (49*(k+1)^2*A.card) hs
    linarith only [h1,h2,Nat.zero_le (k*(k+1)^2*A.card*overlap k n)]
  have hh := longer_count hk hq hmax hc hs'
  rw [one_mul] at hh
  exact pair_select hk (by omega : 1 ≤ longer k (squared k)) hu hm.le
    (fun p h => ⟨(hA p h).1,(hA p h).2.1⟩) hp hh

theorem rich_subset {k : ℕ} (hk : 2200 ≤ k) :
    richMiss k ⊆ lowBand (XL k) := by
  intro n hn
  obtain ⟨hi,he,hfail⟩ := mem_filter.mp hn
  have hx : n ∈ BulkCircle.target (XL k) := by
    unfold BulkCircle.target XL
    rw [show 2*(2:ℕ)^k/2 = 2^k by omega]
    exact mem_filter.mpr ⟨hi,he⟩
  let A := BulkCircle.good (XL k) n
  have hA : ∀ p ∈ A, 4*len k < p ∧ p ≤ 5*len k+1 ∧ p.Prime ∧ (n-p).Prime := by
    intro p hp
    obtain ⟨_,hl,hu,hp',hq⟩ := mem_filter.mp hp
    change p ≤ 4*len k + len k + 1 at hu
    exact ⟨hl,by omega,hp',hq⟩
  have hb : InBand k A := fun p hp => ⟨(hA p hp).1,(hA p hp).2.1⟩
  let w := overlap k n
  obtain ⟨hm,hm',_⟩ := sparse_units hk
  have hw : 0 < w := Nat.gcd_pos_of_pos_right _ (by omega)
  have hf : k ≤ BulkCircle.F (XL k) := by
    apply Nat.le_log_of_pow_le (by decide)
    unfold XL
    omega
  have hwf : w ≤ (BulkCircle.F (XL k))^2 := by
    have hle : w ≤ modulus k := Nat.gcd_le_right _ (by omega)
    nlinarith [Nat.pow_le_pow_left hf 2]
  have hsmall : 49*A.card*(k+1)^2*w.totient ≤ len k * w := by
    by_contra! h
    have hmass : len k * w ≤ 49*(k+1)^2*A.card*w.totient := by
      linarith only [h]
    obtain ⟨_,_,p,hp,_,hg⟩ := rich_pool hk (mem_Ico.mp hi).1 hA hmass
    apply hfail
    refine ⟨p,?_,trivial,hg⟩
    intro i hi'
    obtain ⟨hl,hu⟩ := bounds hk hb (hp i hi').1
    exact ⟨hl,hu,hA _ (hp i hi').1⟩
  have hlog : Real.log (XL k:ℝ) ≤ 7/10*((k:ℝ)+1) := by
    unfold XL
    rw [← pow_succ',Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Nat.cast_add,Nat.cast_one]
    nlinarith [Real.log_two_lt_d9,Nat.cast_nonneg (α:=ℝ) k]
  have hpos : 0 ≤ Real.log (XL k:ℝ) := Real.log_nonneg
    (by exact_mod_cast (show 0 < XL k by unfold XL; positivity))
  refine mem_filter.mpr ⟨hx,w,hw,Nat.gcd_dvd_left _ _,hwf,?_⟩
  have hc : 49*(A.card:ℝ)*((k:ℝ)+1)^2*w.totient ≤ (len k:ℝ)*w := by
    exact_mod_cast hsmall
  change (A.card:ℝ)*Real.log (XL k:ℝ)^2 ≤ density w*((len k:ℝ)/100)
  have hp := Nat.totient_pos.mpr hw
  rw [density,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [hc,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos hlog 2)
    (by positivity : (0:ℝ) ≤ (A.card:ℝ)*w.totient)]

theorem rich_double (e : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ, 2200 ≤ K ∧ ∀ k ≥ K,
      
      ((richMiss k).card:ℝ) * ((k:ℝ)+1)^e ≤ C * (2:ℝ)^k := by
  obtain ⟨C,hC,hbound⟩ := divisor_band e
  obtain ⟨X,hX⟩ := Filter.eventually_atTop.mp hbound
  refine ⟨2^e*C*2,by positivity,max 2200 X,le_max_left _ _,?_⟩
  intro k hk
  have hk' : 2200 ≤ k := by omega
  have hu : X ≤ 2*2^k :=
    le_trans ((by omega : X ≤ k).trans (Nat.lt_two_pow_self).le) (by omega)
  have hs : richMiss k ⊆ lowBand (2*2^k) := rich_subset hk'
  have hl : (k:ℝ)+1 ≤ 2*Real.log ((2*2^k:ℕ):ℝ) := by
    rw [← pow_succ',Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Nat.cast_add,Nat.cast_one]
    nlinarith [Real.log_two_gt_d9,Nat.cast_nonneg (α:=ℝ) k]
  calc
    _ ≤ ((lowBand (2*2^k)).card:ℝ) * (2*Real.log ((2*2^k:ℕ):ℝ))^e :=
      mul_le_mul (Nat.cast_le.mpr (card_le_card hs)) (pow_le_pow_left₀ (by positivity) hl _)
        (by positivity) (by positivity)
    _ = (2:ℝ)^e * (((lowBand (2*2^k)).card:ℝ) *
        (Real.log ((2*2^k:ℕ):ℝ))^e) := by rw [mul_pow]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (hX _ hu) (by positivity :
      (0:ℝ) ≤ 2^e)).trans_eq (by push_cast; ring)



#print axioms rich_cost
#print axioms rich_double
end
end GN53.Slots
