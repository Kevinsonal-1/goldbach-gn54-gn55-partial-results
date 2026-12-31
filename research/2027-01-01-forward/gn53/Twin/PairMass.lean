import CancelWheel
import OptimalTwo
import PairSelect
namespace GN53.Slots
open Finset Packets Packets.Chen Packets.Slice.Front GN53.ChenGrid Filter Real
set_option maxHeartbeats 1800000

lemma reference_count {k : ℕ} (hk : 2200 ≤ k) :
    height k^2*(admiss 2 (modulus k)).card ≤ 32*k := by
  have hp : 0 < Nat.gcd 2 (modulus k) := Nat.gcd_pos_of_pos_left _ (by decide)
  have h1 := Nat.le_mul_of_pos_right (height k^2*(admiss 2 (modulus k)).card)
    (Nat.totient_pos.mpr hp)
  have h2 := (h1.trans (collision_count hk 2)).trans
    (Nat.mul_le_mul_left _ (Nat.gcd_le_left (modulus k) (by decide : 0 < 2)))
  linarith

lemma pair_mass {k n z : ℕ} (hk : 10000000000 ≤ k) (hn : 2^k ≤ n) (hu : n < 2*2^k)
    (he : Even n) (cut : ∀ l : ℕ, l ≤ z ↔ l^8<n)
    (hc : main k n z ≤ 1000*log n*(keep k n).card) :
    height k^2*(admiss n (modulus k)).card*len k ≤
      768000*k*(k+1)^2*(keep k n).card := by
  have hk' : 2200 ≤ k := by omega
  have hm := (sparse_units hk').2.1
  have hz := (z_bounds hk hn hu cut).1
  have hL := (Nat.le_self_pow (by decide : (3:ℕ) ≠ 0) (k+1))
  have hzm : modulus k ≤ z := by omega
  have hz16 : 16 ≤ z := by omega
  have hln := (logs hk hn hu).2.1
  have hzn := (Nat.le_self_pow (by decide : (8:ℕ) ≠ 0) z).trans ((cut z).mp le_rfl).le
  have hl : log z ≤ (k:ℝ)+1 :=
    (log_le_log (by exact_mod_cast (show 0<z by omega)) (by exact_mod_cast hzn : (z:ℝ) ≤ n)).trans hln
  have hmain := (factors hk hn hu he cut).1
  have href := main_lower (k:=k) (n:=2) (by decide) hz16
  have hpl : 0 < log z := log_pos (by exact_mod_cast (show 1<z by omega))
  have h0 := cancel_wheel (k:=k) he hzm
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl
    (by norm_num : (0:ℝ) ≤ 24)) (by positivity : 0 ≤ (admiss 2 (modulus k)).card*main k n z)
  have h2 := mul_le_mul_of_nonneg_left href (Nat.cast_nonneg (α:=ℝ) (admiss n (modulus k)).card)
  have h3 := mul_le_mul_of_nonneg_left h0 (by positivity : 0 ≤ 24*log z)
  have h4 : ((admiss n (modulus k)).card:ℝ)*len k ≤
      24*((k:ℝ)+1)*(admiss 2 (modulus k)).card*main k n z := by
    linarith only [h1,h2,h3]
  have h5 : (height k:ℝ)^2*(admiss 2 (modulus k)).card ≤ 32*k :=
    by exact_mod_cast reference_count hk'
  have h6 := hc.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hln
    (by norm_num : (0:ℝ) ≤ 1000)) (Nat.cast_nonneg _))
  have h7 := mul_le_mul_of_nonneg_left (mul_le_mul h5 h6 hmain (by positivity))
    (by positivity : (0:ℝ) ≤ 24*(k+1))
  have h8 : (height k:ℝ)^2*(admiss n (modulus k)).card*len k ≤
      768000*(k:ℝ)*(k+1)^2*(keep k n).card := by
    linarith only [mul_le_mul_of_nonneg_left h4 (sq_nonneg (height k:ℝ)),h7]
  exact_mod_cast h8

theorem balanced_mass :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, 2^k ≤ n → n < 2*2^k → Even n →
      (∀ x ∈ keep k n, GoodPair n (modulus k) x) ∧
      height k^2*(admiss n (modulus k)).card*len k ≤
        768000*k*(k+1)^2*(keep k n).card := by
  filter_upwards [raw_bound,one_comparison,Packets.Slice.Front.comparison,
    eventually_ge_atTop (10000000000:ℕ)] with k hraw hx hv hk n hn hu he
  have hp : 1 ≤ n := (show 0 < 2^k by positivity).trans_le hn
  obtain ⟨z,cz⟩ := cutoff hp
  obtain ⟨t,ct⟩ := sixth hp
  have h := hx n z t hn hu he cz ct
    (hv n z t hn hu he cz ct ((hraw _ hn hu).trans (by norm_num)))
  refine ⟨?_,pair_mass hk hn hu he cz h.1.1⟩
  intro x hi
  obtain ⟨hl,hpr,hq,_,hr⟩ := mem_filter.mp (mem_filter.mp hi).1
  have hz := z_bounds hk hn hu cz
  have hL := Nat.le_self_pow (by decide : (3:ℕ) ≠ 0) (k+1)
  obtain ⟨hm,hmu,_⟩ := sparse_units (show 2200 ≤ k by omega)
  have hxl := (mem_Ioc.mp hl).1
  refine ⟨hpr,by omega,by omega,?_⟩
  intro l hlf hd
  obtain ⟨hpl,hdl,_⟩ := Nat.mem_primeFactors.mp hlf
  have hh := Nat.le_of_dvd (by omega : 0 < modulus k) hdl
  exact ((cz l).mp (by omega)).not_ge (hr l
    ((Nat.mem_primeFactorsList (by omega : n-x ≠ 0)).mpr ⟨hpl,hd⟩))
#print axioms balanced_mass
end GN53.Slots
