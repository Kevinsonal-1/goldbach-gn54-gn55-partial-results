import LocalEnergy
namespace GN53.Slots.High
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

def deviation (B : ℕ → Finset ℕ) (I : Finset ℕ) (s : ℕ) :=
  ∑ b ∈ I, disjointEnergy (B b) s

def costs (u J h : ℕ) (V : ℕ → ℕ) :=
  ∑ s ∈ Icc 2 h, (u^(h-s)*J^s)*V s

def surviving (B : ℕ → Finset ℕ) (I : Finset ℕ) (u J h : ℕ) :=
  I.filter fun b => Good (B b) u J h

lemma drop_cost {Q : Finset ℕ} {u J h : ℕ} (hg : ¬ Good Q u J h) :
    u^(h-1)*Q.card ≤ u^(h-1)*u + costs u J h (disjointEnergy Q) := by
  by_cases hx : u ≤ Q.card
  · have hz : ¬ ∀ s ∈ Icc 2 h, J^s*disjointEnergy Q s ≤ Q.card^s :=
      fun h' => hg ⟨hx,h'⟩
    push Not at hz
    obtain ⟨s,hi,he⟩ := hz
    obtain ⟨hs,ht⟩ := mem_Icc.mp hi
    apply le_add_left
    refine le_trans ?_ (single_le_sum (f:=fun s => (u^(h-s)*J^s)*disjointEnergy Q s)
      (fun _ _ => Nat.zero_le _) hi)
    rw [show h-1=h-s+(s-1) by omega,pow_add,mul_assoc,mul_assoc]
    apply Nat.mul_le_mul_left
    refine (Nat.mul_le_mul_right Q.card (Nat.pow_le_pow_left hx (s-1))).trans ?_
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    exact he.le
  exact (Nat.mul_le_mul_left _ (le_of_not_ge hx)).trans (Nat.le_add_right _ _)

theorem keep_points {B : ℕ → Finset ℕ} {I : Finset ℕ} {u J h P : ℕ} (hu : 0<u)
    (hP : u^(h-1)*(I.card*u+P) + costs u J h (deviation B I) ≤
      u^(h-1)*(∑ b ∈ I, (B b).card)) :
    P ≤ ∑ b ∈ surviving B I u J h, (B b).card := by
  let X := surviving B I u J h
  have hx : X ⊆ I := filter_subset _ _
  let f := fun b : ℕ => u^(h-1)*u + costs u J h (disjointEnergy (B b))
  have he : ∑ b ∈ I, f b = u^(h-1)*(I.card*u)+costs u J h (deviation B I) := by
    unfold f costs deviation
    rw [sum_add_distrib,sum_const,smul_eq_mul,sum_comm]
    simp_rw [mul_sum]
    congr 1
    ring
  have hd : u^(h-1)*(∑ b ∈ I \ X, (B b).card) ≤ ∑ b ∈ I, f b := by
    rw [mul_sum]
    apply le_trans _ (sum_le_sum_of_subset (f:=f) (sdiff_subset : I \ X ⊆ I))
    refine sum_le_sum fun b hb => drop_cost ?_
    exact fun hg => (mem_sdiff.mp hb).2 (mem_filter.mpr ⟨(mem_sdiff.mp hb).1,hg⟩)
  rw [he] at hd
  rw [← sum_sdiff hx (f:=fun b => (B b).card)] at hP
  change P ≤ ∑ b ∈ X, (B b).card
  apply le_of_mul_le_mul_left _ (show 0 < u^(h-1) by positivity)
  linarith only [hd,hP]

def offdiag (B : ℕ → Finset ℕ) (I : Finset ℕ) :=
  ∑ b ∈ I, (B b).card * ((B b).card - 1)

theorem many_bins {B : ℕ → Finset ℕ} {I X : Finset ℕ} {T P : ℕ} (hs : X ⊆ I)
    (hp : P ≤ ∑ b ∈ X, (B b).card)
    (ht : T*(P+offdiag B I) < P^2) : T < X.card := by
  let W := ∑ b ∈ X, (B b).card
  have he (b : ℕ) : (B b).card^2 = (B b).card + (B b).card*((B b).card-1) := by
    cases (B b).card with
    | zero => simp
    | succ t => simp; ring
  have hm : W^2 ≤ X.card * (W + offdiag B I) := by
    have hh := sum_mul_sq_le_sq_mul_sq X (fun _ => 1) (fun b => (B b).card)
    simp only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one,he,sum_add_distrib] at hh
    exact hh.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left
      (sum_le_sum_of_subset (f:=fun b => (B b).card*((B b).card-1)) hs) _))
  have htp : T < P := by
    by_contra! h
    exact ht.not_ge ((sq P).le.trans (Nat.mul_le_mul h (Nat.le_add_right _ _)))
  change P ≤ W at hp
  by_contra! hle
  have hh := hm.trans (Nat.mul_le_mul_right _ hle)
  have h'' := Nat.mul_le_mul_right (W-P) (show T ≤ P+W by omega)
  have hx : W = P + (W-P) := by omega
  nlinarith only [ht,hh,h'',congrArg (fun z : ℕ => z*(P+W)) hx,congrArg (fun z : ℕ => T*z) hx]

#print axioms keep_points
#print axioms many_bins
end
end GN53.Slots.High
