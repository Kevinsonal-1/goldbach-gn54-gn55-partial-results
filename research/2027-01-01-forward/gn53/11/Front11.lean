import Cover11
namespace GN53.Packets.Slice.Front
open Finset Real Barycenter.BV Barycenter.Sifting Chen
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

def orig (k n H : ℕ) := system (4*len k) (5*len k) H (roots n n)
def squares (n l : ℕ) := (range n).filter fun p => l*l ∣ n-p
def repeated (n z : ℕ) := (n.primesLE \ z.primesLE).biUnion (squares n)

lemma square_card (n l : ℕ) (hl : l.Prime) :
    ((squares n l).card:ℝ) ≤ n*(1/((l:ℝ)*l)) := by
  have hv : 0 < l*l := Nat.mul_pos hl.pos hl.pos
  have h : (squares n l).card ≤ n/(l*l) := by
    let f := fun p => (n-p)/(l*l)
    calc
      _ ≤ (Icc 1 (n/(l*l))).card := by
        apply card_le_card_of_injOn f
        · intro p hp
          obtain ⟨h₀,h₁⟩ := mem_filter.mp hp
          exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd
            (Nat.sub_pos_of_lt (mem_range.mp h₀)) h₁) hv,
            Nat.div_le_div_right (Nat.sub_le _ _)⟩
        intro p hp q hq he
        obtain ⟨h₀,h₁⟩ := mem_filter.mp hp
        obtain ⟨h₂,h₃⟩ := mem_filter.mp hq
        have he' := congrArg (fun t => l*l*t) he
        unfold f at he'
        rw [Nat.mul_div_cancel' h₁,Nat.mul_div_cancel' h₃] at he'
        have := mem_range.mp h₀
        have := mem_range.mp h₂
        omega
      _ = _ := by simp [Nat.card_Icc]
  rw [←mul_div_assoc,mul_one,le_div_iff₀ (by have := hl.pos;positivity)]
  exact_mod_cast (Nat.le_div_iff_mul_le hv).mp h

lemma repeat_card {n z : ℕ} (hz : 16 ≤ z) :
    ((repeated n z).card:ℝ) ≤ n*(1/(z:ℝ)) := by
  let a := 2*(z/2)
  let T := n.primesLE \ z.primesLE
  have hp (l : ℕ) (hl : l∈T) := (Nat.mem_primesLE.mp (mem_sdiff.mp hl).1).2
  have hd (l : ℕ) (hl : l∈T) : a<l := by
    by_contra! h
    exact (mem_sdiff.mp hl).2 (Nat.mem_primesLE.mpr ⟨by unfold a at h; omega,hp _ hl⟩)
  have hs := square_sum T (a:=a) (by unfold a;omega) (by unfold a;omega) hp hd
  rw [←Rat.cast_le (K:=ℝ)] at hs
  push_cast at hs
  have ht := hs.trans (one_div_le_one_div_of_le (by positivity : 0 < (z:ℝ))
    (by exact_mod_cast (show z ≤ 2*a by unfold a;omega)))
  have hu := sum_le_sum (s:=T) (fun l hl => square_card n l (hp l hl))
  rw [←mul_sum] at hu
  refine le_trans ?_ (hu.trans (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg n)))
  exact_mod_cast (card_biUnion_le (s:=T) (t:=squares n))

lemma mark_of_dvd {n p l : ℕ} (hp : p≤n) (hd : l ∣ n-p) (hne : p%l ≠ 0) :
    p%l ∈ roots n n l := by
  have hm := (Nat.modEq_zero_iff_dvd.mpr hd).add_left p
  rw [Nat.add_sub_of_le hp,add_zero] at hm
  exact mem_erase.mpr ⟨hne,mem_insert.mpr (Or.inl hm.symm)⟩

lemma initial {k n H z : ℕ} (hz : 16≤z) (hu : z≤4*len k) (hn : 5*len k+1<n)
    (cut : ∀ l : ℕ, l ≤ z ↔ l^8 < n) :
    (∑ i∈stock (orig k n H) z,(orig k n H).f i) ≤
      log n*(sift k n).card+log n*(n*(1/(z:ℝ))) := by
  let X := orig k n H
  let Q := (stock X z).filter fun p => 4*len k < p ∧ p.Prime
  have he : (∑ i∈stock X z,X.f i) = ∑ i∈Q,log i := by
    unfold Q
    rw [sum_filter]
    rfl
  have hq (p : ℕ) (hp : p∈Q) : 4*len k < p ∧ p ≤ 5*len k ∧ p.Prime := by
    obtain ⟨hs,hl,hpr⟩ := mem_filter.mp hp
    exact ⟨hl,Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hs).1),hpr⟩
  have sub : Q ⊆ sift k n ∪ repeated n z := by
    intro p hp
    obtain ⟨hl,hr,hpr⟩ := hq p hp
    have hd (l : ℕ) (hpr' : l.Prime) (hdiv : l ∣ n-p) : z<l := by
      by_contra! hle
      have hne : p%l ≠ 0 := by
        intro h
        have := (Nat.prime_dvd_prime_iff_eq hpr' hpr).mp (Nat.dvd_of_mod_eq_zero h)
        omega
      exact (mem_filter.mp (mem_filter.mp hp).1).2.2 l (Nat.mem_primesLE.mpr ⟨hle,hpr'⟩)
        (mark_of_dvd (by omega) hdiv hne)
    by_cases hsf : Squarefree (n-p)
    · refine mem_union_left _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl,hr⟩,hpr,by omega,
        hsf.nodup_primeFactorsList,?_⟩)
      intro l h
      exact le_of_not_gt fun hh => (hd _ (Nat.prime_of_mem_primeFactorsList h)
        (Nat.dvd_of_mem_primeFactorsList h)).not_ge ((cut _).mpr hh)
    rw [Nat.squarefree_iff_prime_squarefree] at hsf
    push Not at hsf
    obtain ⟨l,hpr',hdiv⟩ := hsf
    have hdl := (dvd_mul_right l l).trans hdiv
    have hlt := hd l hpr' hdl
    have hle := Nat.le_of_dvd (by omega : 0<n-p) hdl
    exact mem_union_right _ (mem_biUnion.mpr ⟨l,mem_sdiff.mpr
      ⟨Nat.mem_primesLE.mpr ⟨by omega,hpr'⟩,fun h => hlt.not_ge (Nat.mem_primesLE.mp h).1⟩,
      mem_filter.mpr ⟨mem_range.mpr (by omega),hdiv⟩⟩)
  have hc : (Q.card:ℝ) ≤ (sift k n).card+((repeated n z).card:ℝ) :=
    by exact_mod_cast (card_le_card sub).trans (card_union_le _ _)
  have hL : 0 ≤ log n := log_nonneg (by exact_mod_cast (show 1≤n by omega))
  rw [he]
  have hs := sum_le_sum (s:=Q) (g:=fun _ => log n) (f:=fun i : ℕ => log i)
    (fun i hi => log_le_log (by exact_mod_cast (hq _ hi).2.2.pos)
      (by exact_mod_cast (show i ≤ n by have := hq i hi;omega)))
  rw [sum_const,nsmul_eq_mul] at hs
  linarith only [hs,mul_le_mul_of_nonneg_left hc hL,
    mul_le_mul_of_nonneg_left (repeat_card (n:=n) hz) hL]
#print axioms repeat_card
#print axioms initial
end
end GN53.Packets.Slice.Front
