import Front11
namespace GN53.Packets.Slice.Front
open Finset Real Barycenter.BV Barycenter.Sifting Chen
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

lemma miss {n p l : ℕ} (hl : l.Prime) (hp : p ≤ n)
    (h : ¬l ∣ n → ¬l ∣ n-p) : p%l ∉ roots n n l := by
  have ht : third n n l = 0 := by
    unfold third
    rw [Nat.add_sub_of_le (Nat.mod_lt n hl.pos).le,Nat.mod_self]
  intro hh
  have hne := (mem_erase.mp hh).1
  have he : p%l = n%l := by
    simp [roots,ht] at hh
    grind
  have hn : ¬l ∣ n := fun hd => hne (he.trans (Nat.mod_eq_zero_of_dvd hd))
  have hm : n ≡ p [MOD l] := he.symm
  exact h hn ((Nat.modEq_iff_dvd' hp).mp hm.symm)

lemma total_bound {k n H z : ℕ} (hk : 1 ≤ len k) (hn : 5*len k+1<n)
    (cut : ∀ l : ℕ, l ≤ z ↔ l^8 < n) :
    log (4*len k:ℕ)*(total k n:ℝ) ≤ ∑ i∈marked n, onRoot (orig k n H) z i := by
  let X := orig k n H
  unfold total
  rw [Nat.cast_sum,mul_sum]
  refine sum_le_sum fun l hl => ?_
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

#print axioms miss
#print axioms total_bound
end
end GN53.Packets.Slice.Front
