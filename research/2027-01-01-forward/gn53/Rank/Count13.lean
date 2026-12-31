import Flip13
namespace GN53.Sweep
open Real Finset GN53.ChenGrid GN53.Packets GN53.Packets.Chen
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

variable {n k : ℕ}

theorem identity (hn : 0<log n) :
    ∑ a∈cof n,flow k n a = ∑ p∈solid k n,log (n-p:ℕ) := by
  have hs (p : ℕ) (hp : p∈solid k n) := sum_log (sq_term (mem_filter.mp hp).1)
  rw [sum_congr rfl hs]
  unfold flow
  rw [sum_sigma',sum_sigma']
  refine sum_bij' (fun x _ => ⟨n-x.1*x.2,x.2⟩) (fun y _ => ⟨(n-y.1)/y.2,y.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨a,b⟩ h
    obtain ⟨ha,hb⟩ := mem_sigma.mp h
    obtain ⟨hp,hr,_⟩ := forward ha hb
    rw [mem_sigma]
    exact ⟨hp,hr⟩
  · rintro ⟨p,b⟩ h
    obtain ⟨hp,hb⟩ := mem_sigma.mp h
    obtain ⟨ha,hr,_⟩ := reverse hn hp hb
    rw [mem_sigma]
    exact ⟨ha,hr⟩
  · rintro ⟨a,b⟩ h
    obtain ⟨ha,hb⟩ := mem_sigma.mp h
    exact congrArg (fun x => (⟨x,b⟩ : Σ _ : ℕ, ℕ)) (forward ha hb).2.2
  · rintro ⟨p,b⟩ h
    obtain ⟨hp,hb⟩ := mem_sigma.mp h
    exact congrArg (fun x => (⟨x,b⟩ : Σ _ : ℕ, ℕ)) (reverse hn hp hb).2.2
  · intro x _;rfl

lemma is_pair {a b : ℕ} (ha : a∈cof n) (hb : b∈columns k n a) :
    ∃ p : ℕ, 4*len k<p ∧ p≤5*len k ∧ p.Prime ∧ b.Prime ∧
        n=p+a*b ∧ n≤b^8 ∧ b ∉ a.primeFactors := by
  obtain ⟨h₀,h₁,h₂⟩ := mem_filter.mp hb
  have hp := (Nat.mem_primesLE.mp h₀).2
  obtain ⟨hi,hpr,_,_,hrough⟩ := mem_filter.mp h₂
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
  have he := Nat.sub_sub_self h₁.le
  refine ⟨_,hl,hu,hpr,hp,by omega,?_,?_⟩
  · have hm := (forward ha hb).2.1
    exact hrough b ((Nat.mem_primeFactorsList (Nat.mem_primeFactors.mp hm).2.2).mpr
      ⟨hp,(Nat.mem_primeFactors.mp hm).2.1⟩)
  intro h
  have hsq := sq_term h₂
  rw [he] at hsq
  exact Nat.squarefree_iff_prime_squarefree.mp hsq b hp
    (mul_dvd_mul_right ((Nat.mem_primeFactors.mp h).2.1) _)

#print axioms identity
#print axioms is_pair
end
end GN53.Sweep
