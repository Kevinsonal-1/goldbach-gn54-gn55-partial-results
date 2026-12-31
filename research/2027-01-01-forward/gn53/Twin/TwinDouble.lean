import Longer
import PairSelect
import Almost
-- Reuse BonusDouble's long-band comparison, now with a depth depending on n.
namespace GN53.Slots
open Finset Filter Packets
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

def trueDepth (k n : ℕ) := longer k (credit k n)
def pairMiss (k : ℕ) :=
  (Ico (2^k) (2*2^k)).filter (fun n => Even n ∧ ¬DoublePrime k n (trueDepth k n) (fun _ => True))

theorem bounded_overlap {k n b : ℕ} (hk : 2200 ≤ k)
    (h : overlap k n ≤ b*(overlap k n).totient) :
    height k^2/(4*b) ≤ credit k n := by
  have hm := (sparse_units hk).1
  have ho : 0 < overlap k n := Nat.gcd_pos_of_pos_right _ (by omega)
  refine le_max_of_le_right ((Nat.le_div_iff_mul_le (by positivity : 0 < 4*overlap k n)).mpr ?_)
  have h1 := Nat.mul_le_mul_left (4*(height k^2/(4*b))) h
  have h2 := Nat.mul_le_mul_right (overlap k n).totient (Nat.div_mul_le_self (height k^2) (4*b))
  linarith only [h1,h2]

theorem overlap_two {k n : ℕ} (hk : 2200 ≤ k) (h : overlap k n = 2) :
    slots k + Nat.log 3 (height k^2/8) ≤ trueDepth k n := by
  have h' := bounded_overlap (n:=n) (b:=2) hk (by rw [h]; decide)
  exact Nat.add_le_add_left (Nat.log_mono_right h') _

lemma true_pool {k n : ℕ} {A : Finset ℕ} (hk : 2200 ≤ k) (hn : 2^k ≤ n)
    (hA : ∀ p ∈ A, 4*len k < p ∧ p ≤ 5*len k+1 ∧ p.Prime ∧ (n-p).Prime)
    (hmass : len k ≤ 49*(k+1)^2*A.card) :
    Unified k (trueDepth k n) (modulus k) A := by
  obtain ⟨hq,hmax,hs⟩ := credit_bounds hk n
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
  have hc : 0 < A.card := by
    by_contra! hx
    rw [show A.card = 0 by omega,mul_zero] at hmass
    omega
  have hs' : 1*(admiss n (modulus k)).card * credit k n * len k ≤
      256*k*(k+1)^2*A.card := by
    linarith only [Nat.mul_le_mul hs hmass,Nat.zero_le (k*(k+1)^2*A.card)]
  have hh := longer_count hk hq hmax hc hs'
  rw [one_mul] at hh
  exact pair_select hk (by omega : 1 ≤ longer k (credit k n)) hu hm.le
    (fun p h => ⟨(hA p h).1,(hA p h).2.1⟩) hp hh

theorem pair_subset {k : ℕ} (hk : 2200 ≤ k) :
    pairMiss k ⊆ BulkCircle.holes (XL k) := by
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
  have hsmall : 49*A.card*(k+1)^2 ≤ len k := by
    by_contra! h
    have hmass : len k ≤ 49*(k+1)^2*A.card := by
      linarith only [h,Nat.zero_le (A.card*(k+1)^2)]
    obtain ⟨_,_,p,hp,_,hg⟩ := true_pool hk (mem_Ico.mp hi).1 hA hmass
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
  refine mem_filter.mpr ⟨hx,?_⟩
  have hc : 49*((A).card:ℝ)*((k:ℝ)+1)^2 ≤ (len k:ℝ) := by
    exact_mod_cast hsmall
  change ((A).card:ℝ)*Real.log (XL k:ℝ)^2 ≤ (len k:ℝ)/100
  linarith only [hc,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos hlog 2)
    (Nat.cast_nonneg (A).card : (0:ℝ) ≤ _)]


theorem twin_double (e : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ, 2200 ≤ K ∧ ∀ k ≥ K,
      
      ((pairMiss k).card:ℝ) * ((k:ℝ)+1)^e ≤ C * (2:ℝ)^k := by
  obtain ⟨C,hC,hbound⟩ := BulkCircle.band_bound e
  obtain ⟨X,hX⟩ := Filter.eventually_atTop.mp hbound
  refine ⟨2^e*C*2,by positivity,max 2200 X,le_max_left _ _,?_⟩
  intro k hk
  have hk' : 2200 ≤ k := by omega
  have hu : X ≤ 2*2^k :=
    le_trans ((by omega : X ≤ k).trans (Nat.lt_two_pow_self).le) (by omega)
  have hs : pairMiss k ⊆ BulkCircle.holes (2*2^k) := pair_subset hk'
  have hl : (k:ℝ)+1 ≤ 2*Real.log ((2*2^k:ℕ):ℝ) := by
    rw [← pow_succ',Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Nat.cast_add,Nat.cast_one]
    nlinarith [Real.log_two_gt_d9,Nat.cast_nonneg (α:=ℝ) k]
  calc
    _ ≤ ((BulkCircle.holes (2*2^k)).card:ℝ) * (2*Real.log ((2*2^k:ℕ):ℝ))^e :=
      mul_le_mul (Nat.cast_le.mpr (card_le_card hs)) (pow_le_pow_left₀ (by positivity) hl _)
        (by positivity) (by positivity)
    _ = (2:ℝ)^e * (((BulkCircle.holes (2*2^k)).card:ℝ) *
        (Real.log ((2*2^k:ℕ):ℝ))^e) := by rw [mul_pow]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (hX _ hu) (by positivity :
      (0:ℝ) ≤ 2^e)).trans_eq (by push_cast; ring)


#print axioms bounded_overlap
#print axioms overlap_two
#print axioms twin_double
end
end GN53.Slots


