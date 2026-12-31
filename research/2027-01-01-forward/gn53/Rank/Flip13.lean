import Divisors13
import Chen
namespace GN53.Sweep
open Real Finset GN53.ChenGrid GN53.Packets GN53.Packets.Chen
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000

def cof (n : ℕ) := (Icc 2 n).filter (UnitTerm n 21504)
def solid (k n : ℕ) := (sift k n).filter fun p => ¬(n-p).Prime
def columns (k n a : ℕ) := n.primesLE.filter fun b => a*b<n ∧ n-a*b∈sift k n
def flow (k n a : ℕ) := ∑ b∈columns k n a, log b

variable {n p a b k : ℕ}

lemma sq_term (hp : p∈sift k n) : Squarefree (n-p) := by
  obtain ⟨_,_,h₀,h₁,_⟩ := mem_filter.mp hp
  exact (Nat.squarefree_iff_nodup_primeFactorsList (by omega)).mpr h₁

lemma base_term (hn : 0<log n) (hp : p∈sift k n) : UnitTerm n 24576 (n-p) := by
  obtain ⟨_,_,h₀,_,h₁⟩ := mem_filter.mp hp
  refine ⟨h₀,Nat.sub_le _ _,sq_term hp,?_,?_⟩
  · have h₂ := (bands hn h₀.le).1
    have h₃ := log_le_log (by positivity : 0<((n-p:ℕ):ℝ))
      (by exact_mod_cast Nat.sub_le n p : ((n-p:ℕ):ℝ)≤n)
    unfold stepLog at h₂
    by_contra! hh
    have h₄ : (24577:ℝ) ≤ levelBin n (n-p) := by
      exact_mod_cast (by omega : 24577≤levelBin n (n-p))
    linarith only [h₂,h₃,mul_le_mul_of_nonneg_right h₄ hn.le,hn]
  intro r hr
  obtain ⟨hpr,hd,he⟩ := Nat.mem_primeFactors.mp hr
  exact h₁ _ ((Nat.mem_primeFactorsList he).mpr ⟨hpr,hd⟩)

lemma reverse (hn : 0<log n) (hp : p∈solid k n) (hb : b∈(n-p).primeFactors) :
    (n-p)/b ∈ cof n ∧ b∈columns k n ((n-p)/b) ∧ n-((n-p)/b)*b=p := by
  obtain ⟨hs,hno⟩ := mem_filter.mp hp
  have h := base_term hn hs
  obtain ⟨h₀,h₁,h₂⟩ := split_term hn h hb
  obtain ⟨hpr,hd,hne⟩ := Nat.mem_primeFactors.mp hb
  have he : (n-p)/b*b=n-p := Nat.div_mul_cancel hd
  have h₃ := h₂.resolve_left (by
    intro hh;rw [hh,one_mul] at he
    exact hno (he ▸ hpr))
  have h₄ := h₃.idx
  have h₅ := h.pos
  have hv := (mem_Ioc.mp (mem_filter.mp hs).1).1
  refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨h₃.pos,h₃.top⟩,
    ⟨h₃.pos,h₃.top,h₃.sq,by omega,h₃.rough⟩⟩,?_,by omega⟩
  exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr
    ⟨(Nat.le_of_dvd (by omega) hd).trans h.top,hpr⟩,by omega,by rwa [he,Nat.sub_sub_self (by omega)]⟩

lemma forward (ha : a∈cof n) (hb : b∈columns k n a) :
    n-a*b ∈ solid k n ∧ b∈(n-(n-a*b)).primeFactors ∧ (n-(n-a*b))/b=a := by
  obtain ⟨h₀,hlt,hp⟩ := mem_filter.mp hb
  have hpr := (Nat.mem_primesLE.mp h₀).2
  have ha' := (mem_filter.mp ha).2.pos
  have he := Nat.sub_sub_self hlt.le
  have hne : ¬(a*b).Prime := by
    intro hh
    have h₁ := (Nat.dvd_prime hh).mp (dvd_mul_right a b)
    have h₂ := Nat.mul_lt_mul_of_pos_left hpr.one_lt (by omega : 0<a)
    omega
  exact ⟨mem_filter.mpr ⟨hp,by rwa [he]⟩,
    by rw [he];exact Nat.mem_primeFactors.mpr ⟨hpr,dvd_mul_left _ _,
      Nat.mul_ne_zero (by omega) hpr.ne_zero⟩,by rw [he,Nat.mul_div_cancel _ hpr.pos]⟩

#print axioms reverse
#print axioms forward
end
end GN53.Sweep
