import Core9
namespace GN53.Packets.Fresh
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

def clean (n z u : ℕ) := u<n ∧ (n-u).primeFactorsList.length ≤ 2 ∧ Rough z (n-u)
def Same (A : Finset ℕ) (q : ℕ) := ∀ u∈A, ∀ v∈A, u%q=v%q
def conflicts (n : ℕ) (A : Finset ℕ) (r : ℕ) := A.filter fun v => r ∣ n-v

variable {n q z r u t : ℕ} {A : Finset ℕ}

lemma collisions (hpos : 0<q*z) (ha : ∀ v∈A, clean n z v) (hs : Same A q)
    (hu : u∈A) (hr : r.Prime) (hd : r ∣ n-u) (hq : q.Coprime r) :
    ((conflicts n A r).erase u).card * (q*z) ≤ n := by
  have hz := lt_of_not_ge fun h => (ha u hu).2.2 _ hr h hd
  let B := conflicts n A r
  let f := fun x : ℕ => x/(q*z)
  have sep (a b : ℕ) (ha' : a∈B) (hb : b∈B) (he : f a=f b) : a≤b := by
    obtain ⟨h₁,h₂⟩ := mem_filter.mp ha'
    obtain ⟨h₃,h₄⟩ := mem_filter.mp hb
    have := (ha a h₁).1
    by_contra! h
    have hh : q*r ∣ a-b := hq.mul_dvd_of_dvd_of_dvd
      ((Nat.modEq_iff_dvd' h.le).mp (hs b h₃ a h₁))
      (by rw [show a-b=n-b-(n-a) by omega]; exact Nat.dvd_sub h₄ h₂)
    have h₅ := (Nat.mul_le_mul_left q hz.le).trans (Nat.le_of_dvd (by omega) hh)
    have hp := hpos
    have h₆ := Nat.div_mul_le_self b (q*z)
    have h₇ := Nat.lt_mul_div_succ a hp
    rw [mul_add,mul_one,mul_comm (q*z)] at h₇
    unfold f at he
    rw [he] at h₇
    omega
  have hcard : B.card ≤ n/(q*z)+1 := by
    rw [←card_range (n/(q*z)+1)]
    apply card_le_card_of_injOn f
    · intro x h
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (ha x (mem_filter.mp h).1).1.le))
    intro x hx y hy hh
    exact le_antisymm (sep x y hx hy hh) (sep y x hy hx hh.symm)
  have h₀ : u ∈ B := mem_filter.mpr ⟨hu,hd⟩
  have h₁ := card_erase_add_one h₀
  exact (Nat.mul_le_mul_right _ (show (B.erase u).card ≤ n/(q*z) by omega)).trans
    (Nat.div_mul_le_self _ _)

lemma blocked (hz : 3≤z) (ha : ∀ v∈A, clean n z v) (hs : Same A q)
    (hu : u∈A) (hq : ∃ j:ℕ,q=3^j) :
    ((A.erase u).filter fun v => ¬Nat.Coprime (n-u) (n-v)).card * (q*z) ≤ 2*n := by
  let S := (n-u).primeFactorsList.toFinset
  let B := fun r => (conflicts n A r).erase u
  have hh : (A.erase u).filter (fun v => ¬Nat.Coprime (n-u) (n-v)) ⊆ S.biUnion B := by
    intro v h
    obtain ⟨hv,hb⟩ := mem_filter.mp h
    obtain ⟨r,hp,hd,he⟩ := Nat.Prime.not_coprime_iff_dvd.mp hb
    exact mem_biUnion.mpr ⟨r,List.mem_toFinset.mpr
      ((Nat.mem_primeFactorsList (Nat.sub_ne_zero_of_lt (ha u hu).1)).mpr ⟨hp,hd⟩),
      mem_erase.mpr ⟨(mem_erase.mp hv).1,mem_filter.mpr ⟨(mem_erase.mp hv).2,he⟩⟩⟩
  refine le_trans (Nat.mul_le_mul_right _ ((card_le_card hh).trans card_biUnion_le)) ?_
  rw [sum_mul]
  have hcard : S.card ≤ 2 := (List.toFinset_card_le _).trans (ha u hu).2.1
  refine (sum_le_sum (g:=fun _ => n) ?_).trans (by simpa using Nat.mul_le_mul_right n hcard)
  intro r h
  have hp := Nat.prime_of_mem_primeFactorsList (List.mem_toFinset.mp h)
  have hd := Nat.dvd_of_mem_primeFactorsList (List.mem_toFinset.mp h)
  have hlt : 3 < r := lt_of_not_ge fun h => (ha u hu).2.2 _ hp (h.trans hz) hd
  obtain ⟨j,rfl⟩ := hq
  exact collisions (by positivity) ha hs hu hp hd ((Nat.coprime_primes (by decide : Nat.Prime 3) hp).mpr hlt.ne |>.pow_left j)

#print axioms collisions
#print axioms blocked
end
end GN53.Packets.Fresh
