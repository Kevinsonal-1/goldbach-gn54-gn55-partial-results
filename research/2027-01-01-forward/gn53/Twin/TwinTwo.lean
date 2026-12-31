import PairMass
import Longer
namespace GN53.Slots
open Finset Packets Packets.Chen Filter
open scoped Classical
set_option maxHeartbeats 1800000

def doubled (k : ℕ) := longer k (height k^2/6000)

lemma double_cost {k n : ℕ} (hk : 2200 ≤ k) (hh : 6000 ≤ height k)
    (hc : 0 < (keep k n).card)
    (hb : height k^2*(admiss n (modulus k)).card*len k ≤
      768000*k*(k+1)^2*(keep k n).card) :
    2 ≤ doubled k ∧ doubled k ≤ k ∧
    2*((admiss n (modulus k)).card*(3^(doubled k)-1)) < (keep k n).card := by
  have hq : 1 ≤ height k^2 / 6000 := Nat.div_pos
    (hh.trans (Nat.le_self_pow (by decide) _)) (by decide)
  obtain ⟨hl,hu,_⟩ := longer_bounds hk hq (Nat.div_le_self _ _)
  refine ⟨hl,hu,longer_count hk hq (Nat.div_le_self _ _) hc ?_⟩
  have h := Nat.mul_le_mul_right ((admiss n (modulus k)).card*len k)
    (Nat.div_mul_le_self (height k^2) 6000)
  linarith only [h,hb]

theorem double_two :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, 2^k ≤ n → n < 2*2^k → Even n →
      Retained k n (doubled k) ∧ doubled k ≤ twoMax k n ∧
      (¬ GN53.target k n →
        Unified k (doubled k) (modulus k) (products k n)) := by
  filter_upwards [balanced_mass,high_enough 6000,eventually_ge_atTop (2200:ℕ),
      two_population,pointwise_optimal_two]
    with k hb hh hk hpop hopt n hn hu he
  obtain ⟨hp,hb⟩ := hb n hn hu he
  have hc : 0 < (keep k n).card := by
    have h := hpop n hn hu he
    have hd := (sizes hk).1
    by_contra! hx
    rw [show (keep k n).card=0 by omega,mul_zero] at h
    omega
  obtain ⟨hl,hd,hbig⟩ := double_cost hk hh hc hb
  have hm := (sparse_units hk).1.le
  have ht := retained_pair hk (by omega) hd hm hp hbig
  have ht' := ht
  obtain ⟨j,hj,p,hp',hg⟩ := ht'
  have hmax := (hopt n hn hu he).2.2.2.1
  have hf : twoRule k n (doubled k) p := by
    intro i hi
    obtain ⟨hl,hN,_,_,hpr,hq,_,_,hv,_⟩ := hp' i hi
    exact ⟨hl,hN,hpr,hq,hv.le.trans (mem_Icc.mp hj).2⟩
  refine ⟨ht,hmax _ ⟨p,hf,hg n hn⟩,?_⟩
  intro hfail
  have ha := products_on_failure hk hn hfail (by omega) (hpop n hn hu he)
  have hs : InBand k (products k n) := by
    intro x hx
    have hx' := (mem_filter.mp hx).1
    obtain ⟨hl',hu'⟩ := mem_Ioc.mp (mem_filter.mp (mem_filter.mp hx').1).1
    exact ⟨hl',by omega⟩
  have hmore := ha.2.1
  exact pair_select hk (by omega) hd hm hs (fun x hx => hp _ (mem_filter.mp hx).1) (by omega)

#print axioms double_two
end GN53.Slots

