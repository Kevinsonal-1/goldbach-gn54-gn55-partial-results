import Density
namespace GN53.Sweep
open Real Finset GN53.ChenGrid
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

structure UnitTerm (n j x : ℕ) : Prop where
  pos : 1<x
  top : x≤n
  sq : Squarefree x
  idx : levelBin n x≤j
  rough : ∀ r∈x.primeFactors, n≤r^8

variable {n j x p : ℕ}

lemma sum_log {v : ℕ} (hs : Squarefree v) :
    log v=∑ p∈v.primeFactors,log p := by
  have h : (∏ p∈v.primeFactors,(p:ℝ))=v := by
    rw [←Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hs]
  exact (congrArg log h).symm.trans (Real.log_prod fun p hp =>
    by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)

lemma lower_index (hn : 0<log n) (hp : 0<p) (hr : n≤p^8) :
    3072≤levelBin n p := by
  have h := (bands (n:=n) hn hp).2
  have h' : 0<n := by by_contra! hh;simp [show n=0 by omega] at hn
  have hl := log_le_log (by positivity : (0:ℝ)<n)
    (by exact_mod_cast hr : (n:ℝ)≤(p:ℝ)^8)
  rw [log_pow] at hl
  unfold stepLog at h
  push_cast at hl
  by_contra! hh
  have hu : (levelBin n p:ℝ)≤3071 := by exact_mod_cast (show levelBin n p≤3071 by omega)
  linarith only [h,hl,mul_le_mul_of_nonneg_right hu hn.le]

lemma merge (hn : 0<log n) (hx : 0<x) (hp : 0<p) :
    levelBin n p+levelBin n x ≤ levelBin n (p*x) := by
  have h := (bands hn (Nat.mul_pos hp hx)).2
  rw [Nat.cast_mul,log_mul (by positivity) (by positivity)] at h
  have ht : 0<stepLog n := by unfold stepLog;positivity
  have h₁ := (bands hn hp).1
  have h₂ := (bands hn hx).1
  by_contra! hh
  have h₃ : (levelBin n (p*x):ℝ)+1≤levelBin n p+(levelBin n x:ℝ) := by
    exact_mod_cast (show levelBin n (p*x)+1≤levelBin n p+levelBin n x from hh)
  linarith only [h,h₁,h₂,mul_le_mul_of_nonneg_right h₃ ht.le]

lemma split_term (hn : 0<log n) (h : UnitTerm n j x) (hp : p∈x.primeFactors) :
    3072≤levelBin n p ∧ levelBin n p≤j ∧
    (x/p=1 ∨ UnitTerm n (j-levelBin n p) (x/p)) := by
  obtain ⟨hpr,hd,hx⟩ := Nat.mem_primeFactors.mp hp
  have he := Nat.mul_div_cancel' hd
  have hq : 0<x/p := Nat.div_pos (Nat.le_of_dvd (by omega) hd) hpr.pos
  have hh := merge hn hq hpr.pos
  rw [he] at hh
  have hi := h.idx
  refine ⟨lower_index hn hpr.pos (h.rough p hp),by omega,?_⟩
  by_cases h₁ : x/p=1
  · exact Or.inl h₁
  have hd' : x/p ∣ x := ⟨p,by rw [mul_comm,he]⟩
  exact Or.inr ⟨by omega,(Nat.div_le_self _ _).trans h.top,Squarefree.squarefree_of_dvd hd' h.sq,
    by omega,fun r hr => h.rough r (Nat.primeFactors_mono hd' hx hr)⟩

lemma charge (hn : 0<log n) (h : UnitTerm n j x) :
    (levelBin n x:ℝ) ≤ ∑ p∈x.primeFactors,((levelBin n p:ℝ)+1) := by
  have ht : 0<stepLog n := by unfold stepLog;positivity
  apply le_of_mul_le_mul_right _ ht
  rw [sum_mul]
  exact (bands hn h.pos.le).1.trans ((sum_log h.sq).le.trans
    (sum_le_sum (fun p hp => (bands hn (Nat.prime_of_mem_primeFactors hp).pos).2.le)))

#print axioms sum_log
#print axioms split_term
#print axioms charge
end
end GN53.Sweep
