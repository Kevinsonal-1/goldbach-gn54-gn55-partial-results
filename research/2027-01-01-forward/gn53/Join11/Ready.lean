import Decode
open Finset Real Filter GN53.Packets Barycenter.BV Barycenter.Sifting
open scoped Classical
noncomputable section
namespace GN53.ChenMean
set_option maxHeartbeats 1800000

def portion (a : ℕ → ℝ) (X Y U q r : ℕ) :=
  ∑ m ∈ (Ioc Y X).filter (fun m => m ≡ r [MOD q]), grain a U m

lemma decode (a : ℕ → ℝ) {X Y U : ℕ} (hy : Y ≤ X) (hu : 1 ≤ U) (q r : ℕ) :
    portion a X Y U q r = (ap (fun i => a i) X U q r - ap (fun i => a i) Y U q r).re := by
  rw [Complex.sub_re,fold_ap _ _ _ _ _ hu,fold_ap _ _ _ _ _ hu,
    ←sum_sdiff_eq_sub (Icc_subset_Icc le_rfl hy),portion,sum_filter]
  refine sum_congr ?_ (fun _ _ => rfl)
  ext i
  simp
  omega

def dev (a : ℕ → ℝ) (X Y U q r : ℕ) :=
  |portion a X Y U q r - portion a X Y U 1 0 / q.totient|

lemma residue (a : ℕ → ℝ) (X Y U q : ℕ) :
    ∃ r : ℕ, r.Coprime q ∧ ∀ s : ℕ, 0 < q → s.Coprime q →
      dev a X Y U q s ≤ dev a X Y U q r := by
  by_cases h : 0 < q
  · let A := (range q).filter fun t => t.Coprime q
    have hA : A.Nonempty := ⟨1%q,mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ h),
      (Nat.mod_modEq 1 q).gcd_eq.trans (Nat.coprime_one_left q)⟩⟩
    obtain ⟨r,hr,hh⟩ := exists_max_image A (dev a X Y U q) hA
    refine ⟨r,(mem_filter.mp hr).2,?_⟩
    intro s _ hs
    have h₁ : dev a X Y U q s = dev a X Y U q (s%q) := by
      have e : portion a X Y U q s = portion a X Y U q (s%q) := by
        unfold portion
        apply sum_congr _ (fun _ _ => rfl)
        ext m
        rw [mem_filter,mem_filter]
        simp only [Nat.ModEq,Nat.mod_mod]
      rw [dev,dev,e]
    exact h₁.trans_le (hh _ (mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ h),
      (Nat.mod_modEq s q).gcd_eq.trans hs⟩))
  exact ⟨1,Nat.coprime_one_left q,fun _ he => (h he).elim⟩

def peak (a : ℕ → ℝ) (X Y U q : ℕ) := (residue a X Y U q).choose

def model (a : ℕ → ℝ) (X Y U Q : ℕ) (B : ℕ → Finset ℕ) : Data where
  N := X+1
  D := Q
  mass := portion a X Y U 1 0
  B := B
  f := fun m => if Y < m then grain a U m else 0
  E := fun q => if q ≤ Q then dev a X Y U q (peak a X Y U q) else 0

lemma eligible {a : ℕ → ℝ} (ha : ∀ i, a i ∈ Set.Icc (0:ℝ) 1)
    (X Y U Q : ℕ) (B : ℕ → Finset ℕ) : Ready (model a X Y U Q B) := by
  refine ⟨?_,?_,?_,?_⟩
  · simp only [model,portion]
    exact sum_nonneg fun i _ => (grain_bounds ha U i).1
  · intro m
    simp only [model]
    split
    · exact (grain_bounds ha U m).1
    exact le_rfl
  · intro q
    simp only [model,dev]
    split <;> positivity
  intro q r hq hQ hr
  change q ≤ Q at hQ
  have eq : actual (model a X Y U Q B) ∅ q r = portion a X Y U q r := by
    change (∑ m ∈ Pool (X+1) q r B ∅, if Y < m then grain a U m else 0) = _
    rw [←sum_filter,portion]
    refine sum_congr ?_ (fun _ _ => rfl)
    ext i
    rw [mem_filter,Pool,mem_filter,mem_filter,mem_range,mem_Ioc]
    simp only [notMem_empty,IsEmpty.forall_iff,implies_true,and_true]
    grind
  rw [dif,eq,base,prod_empty,mul_one]
  change dev a X Y U q r ≤ if q ≤ Q then _ else _
  rw [ite_eq_left hQ]
  exact (residue a X Y U q).choose_spec.2 r hq hr

lemma dev_cap {a : ℕ → ℝ} (ha : ∀ i, a i ∈ Set.Icc (0:ℝ) 1)
    {X n q : ℕ} (hx : X ≤ n) (hq : 0 < q) (hn : q ≤ n) (Y U r : ℕ) :
    dev a X Y U q r ≤ 4*n*log n/q.totient := by
  have hl : 0 ≤ log n := log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have ht : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have lower (d s : ℕ) : 0 ≤ portion a X Y U d s := sum_nonneg fun i _ => (grain_bounds ha U i).1
  have upper (d s : ℕ) (hd : 0 < d) (hd' : d ≤ n) :
      portion a X Y U d s ≤ 3*n*log n/d := by
    let S := Pool (n+1) d s (fun _ => ∅) ∅
    have sub : (Ioc Y X).filter (fun m => m ≡ s [MOD d]) ⊆ S := by
      intro m hm
      obtain ⟨hi,he⟩ := mem_filter.mp hm
      exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_Ioc.mp hi; omega),he,by simp⟩
    have ht' := (abs_le.mp (base_error (n+1) d s hd (fun _ => ∅))).2
    rw [←Rat.cast_le (K:=ℝ)] at ht'
    push_cast at ht'
    have hd₁ : (1:ℝ) ≤ d := by exact_mod_cast hd
    have hd₂ : (d:ℝ) ≤ n := by exact_mod_cast hd'
    have hd₃ : (0:ℝ)<d := by linarith
    have hc : (S.card:ℝ) ≤ 3*n/d := by
      rw [sub_le_comm,le_div_iff₀ hd₃] at ht'
      rw [le_div_iff₀ hd₃]
      unfold S
      linarith
    refine (sum_le_sum (g:=fun _ => log n) (fun m hm => (grain_bounds ha U m).2.trans
      (log_le_log (by exact_mod_cast (mem_Ioc.mp (mem_filter.mp hm).1).1.bot_lt)
        (by exact_mod_cast ((mem_Ioc.mp (mem_filter.mp hm).1).2.trans hx))))).trans ?_
    rw [sum_const,nsmul_eq_mul,←div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card sub)).trans hc) hl
  have ht' : 3*n*log n ≤ 4*n*log n := by gcongr; norm_num
  have h₁ := upper 1 0 (by decide) (by omega)
  rw [Nat.cast_one,div_one] at h₁
  have h₂ := (upper q r hq hn).trans ((div_le_div_of_nonneg_left (by positivity) ht (by exact_mod_cast Nat.totient_le q)).trans (div_le_div_of_nonneg_right ht' ht.le))
  rw [dev,abs_le]
  constructor
  · linarith [lower q r,div_le_div_of_nonneg_right (h₁.trans ht') ht.le]
  linarith [div_nonneg (lower 1 0) ht.le]

#print axioms decode
#print axioms residue
#print axioms eligible
#print axioms dev_cap
end GN53.ChenMean



