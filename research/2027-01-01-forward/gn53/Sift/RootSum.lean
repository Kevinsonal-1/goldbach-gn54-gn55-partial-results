import RootOrth
namespace GN53.Slots.Energy
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

def cuts (P : Finset ℕ) (R : ℕ) := P.powerset.filter fun S => period S ≤ R
def G (B : Roots) (P : Finset ℕ) (R : ℕ) := ∑ S ∈ cuts P R, weight B S
def F (B : Roots) (P : Finset ℕ) (R x : ℕ) := ∑ S ∈ cuts P R, term B S x
variable {B : Roots} {S T P : Finset ℕ} {R : ℕ}

lemma cut_sub (h : S ∈ cuts P R) : S ⊆ P := mem_powerset.mp (mem_filter.mp h).1

lemma cuts_card (hp : ∀ p ∈ P, Nat.Prime p) (R : ℕ) : (cuts P R).card ≤ R := by
  have hs (S : Finset ℕ) (h : S ∈ cuts P R) : ∀ p∈S, Nat.Prime p :=
    fun p i => hp p (cut_sub h i)
  conv_rhs => rw [show R = (Icc 1 R).card by simp] -- cardinality of positive periods
  apply card_le_card_of_injOn period
  · intro S h
    exact mem_Icc.mpr ⟨prod_pos (fun p i => (hs S h p i).pos),(mem_filter.mp h).2⟩
  intro S h T ht he
  have hS : (period S).primeFactors = S := Nat.primeFactors_prod (hs S h)
  have hT : (period T).primeFactors = T := Nat.primeFactors_prod (hs T ht)
  exact hS.symm.trans ((congrArg Nat.primeFactors he).trans hT)

lemma term_bound (h : ∀ p∈S, valid B p) (x : ℕ) : |term B S x| ≤ 1 := by
  unfold term
  rw [abs_prod]
  refine prod_le_one₀ (fun _ _ => abs_nonneg _) fun p i => ?_
  obtain ⟨hl,hu⟩ := wt_bounds (h p i)
  unfold localF
  split
  · norm_num
  rwa [abs_of_nonneg hl]

lemma periodic_sum {L : ℕ} (hL : 0 < L) (f : ℕ → ℝ)
    (hper : ∀ x, f (L+x) = f x) (h1 : ∀ x, f x ≤ 1)
    {a : ℝ} (ha : 0 ≤ a) (hf : ∑ x ∈ range L, f x = L*a)
    (D : ℕ) : ∑ x ∈ range D, f x ≤ D*a+L := by
  induction D using Nat.strong_induction_on with
  | ind D ih =>
    by_cases h : D < L
    · refine (sum_le_sum (g:=fun _ => (1:ℝ)) (fun i _ => h1 i)).trans ?_
      simp only [sum_const,card_range,nsmul_eq_mul,mul_one]
      exact (Nat.cast_le.mpr h.le).trans (le_add_of_nonneg_left (by positivity))
    have h' := ih (D-L) (by omega)
    conv_lhs => rw [show D=L+(D-L) by omega,sum_range_add,hf]
    simp_rw [hper]
    rw [Nat.cast_sub (by omega : L≤D)] at h'
    linarith

lemma pair_sum (hs : S ∈ cuts P R) (ht : T ∈ cuts P R)
    (hb : ∀ p∈P, valid B p) (D : ℕ) :
    (∑ x ∈ range D, term B S x * term B T x) ≤
      (if S=T then D*weight B S else 0) + (R:ℝ)^2 := by
  have hp : ∀ p∈S ∪ T, valid B p := fun p i => hb p (union_subset (cut_sub hs) (cut_sub ht) i)
  have hl : 0 < period (S ∪ T) := prod_pos fun p i => (hp p i).1.pos
  have hu : period (S ∪ T) ≤ R^2 := by
    refine le_trans (Nat.le_mul_of_pos_right _ (show 0 < period (S ∩ T) from
      prod_pos fun p i => (hb p (cut_sub hs (mem_inter.mp i).1)).1.pos)) ?_
    unfold period
    rw [prod_union_inter,sq]
    exact Nat.mul_le_mul (mem_filter.mp hs).2 (mem_filter.mp ht).2
  have hper (x : ℕ) : term B S (period (S ∪ T)+x) * term B T (period (S ∪ T)+x) =
      term B S x * term B T x := by
    rw [expand_pair,expand_pair]
    refine prod_congr rfl fun p i => ?_
    have hd : p ∣ period (S ∪ T) := dvd_prod_of_mem id i
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd hd,zero_add,Nat.mod_mod]
  have h1 (x : ℕ) : term B S x * term B T x ≤ 1 := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (term_bound (fun p i => hb p (cut_sub hs i)) _)).trans
      (term_bound (fun p i => hb p (cut_sub ht i)) _)
  have ha : 0 ≤ if S=T then weight B S else 0 := by
    split
    · exact prod_nonneg (fun p i => (wt_bounds (hb p (cut_sub hs i))).1)
    exact le_rfl
  have hf := orthogonal hp
  rw [show (if S=T then (period (S ∪ T):ℝ)*weight B S else 0) = (period (S ∪ T):ℝ)*(if S=T then weight B S else 0) by rw [mul_ite,mul_zero]] at hf
  have h := periodic_sum hl (fun x => term B S x * term B T x) hper h1 ha hf D
  rw [mul_ite,mul_zero] at h
  exact h.trans (add_le_add le_rfl (by exact_mod_cast hu))

theorem square_sum (hb : ∀ p∈P, valid B p) (R D : ℕ) :
    (∑ x ∈ range D, F B P R x ^ 2) ≤ D*G B P R + (R:ℝ)^4 := by
  have hh := cuts_card (P:=P) (fun p i => (hb p i).1) R
  have h1 : (∑ x ∈ range D, F B P R x ^ 2) =
      ∑ S ∈ cuts P R, ∑ T ∈ cuts P R, ∑ x ∈ range D, term B S x * term B T x := by
    unfold F
    simp_rw [sq,sum_mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [h1]
  refine le_trans (sum_le_sum fun S hs => sum_le_sum fun T ht => pair_sum hs ht hb D) ?_
  simp_rw [sum_add_distrib,sum_ite_eq]
  have he : ∀ S ∈ cuts P R,
      (if S ∈ cuts P R then (D:ℝ)*weight B S else 0) = D*weight B S :=
    fun _ i => by simp [i]
  rw [sum_congr rfl he,←mul_sum]
  refine add_le_add le_rfl ?_
  simp only [sum_const,nsmul_eq_mul]
  have hR : ((cuts P R).card:ℝ) ≤ R := by exact_mod_cast hh
  calc
    _ ≤ (R:ℝ)*(R*(R:ℝ)^2) := by gcongr
    _ = _ := by ring

#print axioms pair_sum
#print axioms square_sum
end
end GN53.Slots.Energy

