import Grid14
namespace GN53.Narrow
open Real Finset Filter GN53.Packets GN53.Packets.Chen GN53.Packets.Slice GN53.Packets.Slice.Front GN53.ChenGrid
open Barycenter.BV
open Barycenter.BV.Dynamic.Cut (depth)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
variable {k n z a b i : ℕ}

open Barycenter.Sifting

-- The one-prime step of eleventh/Hits11.total_bound.
lemma single_bound {k n H z : ℕ} (hk : 1 ≤ len k) (hn : 5*len k+1<n)
    {l : ℕ} (hl : l∈marked n) (cut : ∀ l : ℕ, l ≤ z ↔ l^8 < n) :
    log (4*len k:ℕ)*((hits k n l).card:ℝ) ≤ onRoot (orig k n H) z l := by
  let X := orig k n H
  obtain ⟨hl,_,_,hln⟩ := mem_filter.mp (mem_filter.mp hl).1
  have sub : hits k n l ⊆ (stock X z).filter fun p => p%l ∈ X.B l := by
    intro p hp
    obtain ⟨hi,hpr,hd,hmiss⟩ := mem_filter.mp hp
    obtain ⟨h₀,h₁⟩ := mem_Ioc.mp hi
    have hn' : ¬l ∣ n := hln.2
    have hne : p%l ≠ 0 := by
      intro he
      exact hn' (by rw [← Nat.add_sub_of_le (by omega : p ≤ n)]; exact dvd_add (Nat.dvd_of_mod_eq_zero he) hd)
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le h₁),?_,?_⟩,
      mark_of_dvd (by omega) hd hne⟩
    · change p%1=0%1
      omega
    intro i hi
    obtain ⟨hi,hq⟩ := Nat.mem_primesLE.mp hi
    exact miss hq (by omega) (fun hd' => hmiss i hq hd' ((cut i).mp hi))
  have hpos : Ready X := input (by omega : 4*len k ≤ 5*len k) H _
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=X.f) sub (fun i _ _ => hpos.2.1 i))
  rw [mul_comm,←nsmul_eq_mul,←sum_const]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hi,hpr,_⟩ := mem_filter.mp hp
  have h₀ := (mem_Ioc.mp hi).1
  change log (4*len k:ℕ) ≤ intervalWeight (4*len k) p
  rw [intervalWeight,ite_eq_left (show 4*len k < p ∧ p.Prime from ⟨h₀,hpr⟩)]
  exact log_le_log (by exact_mod_cast (show 0 < 4*len k by omega)) (by exact_mod_cast h₀.le)


lemma assign (hk : 2200≤k) (hu : n<2*2^k) (ha : a∈Sweep.cof n)
    (hb : b∈Sweep.columns k n a) (hs : b^4<n) :
    b∈smallB n ∧ n-a*b∈hits k n b := by
  obtain ⟨p,h₁,h₂,hp,hpr,he,hr,_⟩ := Sweep.is_pair ha hb
  have ht : n-a*b=p := by omega
  have hd : b ∣ n-p := by rw [show n-p=a*b by omega];exact dvd_mul_left _ _
  have hh : b^3<n := (Nat.pow_le_pow_right hpr.pos (by decide : 3≤4)).trans_lt hs
  have hnr : ¬ b ∣ n := by
    intro h
    have h₀ : b ∣ p := by rw [show p=n-(n-p) by omega];exact Nat.dvd_sub h hd
    have he' := (Nat.prime_dvd_prime_iff_eq hpr hp).mp h₀
    subst b
    exact hh.not_ge (endpoint hk hu h₁).le
  have hlt : b<n := by
    have := Nat.pow_le_pow_right hpr.pos (by decide : 1≤3)
    rw [pow_one] at this
    exact this.trans_lt hh
  have hh' : light n b := by
    unfold light
    rw [show 24=4*6 from rfl,pow_mul]
    exact (Nat.pow_lt_pow_left hs (by decide : 6 ≠ 0)).trans_le
      (Nat.pow_le_pow_right (by omega) (by decide))
  have hm := (mem_filter.mp hb).2.2
  rw [ht] at hm ⊢
  refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_range.mpr hlt,hpr,hr,hh,hnr⟩,hh'⟩,hs⟩,mem_filter.mpr
    ⟨mem_Ioc.mpr ⟨h₁,h₂⟩,hp,hd,?_⟩⟩
  intro l hl _ hpow hd'
  exact hpow.not_ge ((mem_filter.mp hm).2.2.2.2 _
    ((Nat.mem_primeFactorsList (by have := (mem_filter.mp hm).2.2.1;omega)).mpr ⟨hl,hd'⟩))

#print axioms single_bound
#print axioms assign
end
end GN53.Narrow
