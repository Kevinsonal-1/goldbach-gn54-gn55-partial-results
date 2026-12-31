import Sieve10
import Gain9
namespace Barycenter.BV.Dynamic
open Sifting Finset Real Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000

def kept (X : Data) (z : ℕ) := (stock X z).filter fun i =>
  0 < X.f i ∧ (marks X.B z i id).card ≤ 2 ∧ ∀ l∈mediumSet z, i%(l*l) ∉ X.B (l*l)

lemma retain {X : Data} {z : ℕ} (h : Fits X z)
    (sq : ∑ l∈mediumSet z, onRoot X z (l*l) ≤ mass0 X z/10000) :
    mass0 X z ≤ 125 * ∑ i∈kept X z, X.f i := by
  let f := fun i => marks X.B z i id
  let g := fun i => marks X.B z i (fun l => l*l)
  have ineq (i : ℕ) (hi : i ∈ stock X z) :
      3 * X.f i ≤ (f i).card*X.f i + 3*((g i).card*X.f i) +
        3*(if i ∈ kept X z then X.f i else 0) := by
    have hp := h.ready.2.1 i
    have h1 : 0 ≤ (f i).card*X.f i := by positivity
    have h2 : 0 ≤ (g i).card*X.f i := by positivity
    split
    · linarith
    rename_i hm
    by_cases hz : 0 < X.f i
    · by_cases hf : (f i).card ≤ 2
      · have hg : (g i).Nonempty := by
          by_contra hem
          exact hm (mem_filter.mpr ⟨hi,hz,hf,fun l hl hh =>
            hem ⟨l,mem_filter.mpr ⟨hl,hh⟩⟩⟩)
        have h₁ : (1:ℝ) ≤ (g i).card := by exact_mod_cast card_pos.mpr hg
        linarith [mul_le_mul_of_nonneg_right h₁ hp]
      have h₂ : (3:ℝ) ≤ (f i).card := by exact_mod_cast (show 3 ≤ (f i).card by omega)
      linarith [mul_le_mul_of_nonneg_right h₂ hp]
    linarith
  have hh := sum_le_sum ineq
  unfold f g at hh
  have he : (stock X z).filter (fun i => i ∈ kept X z) = kept X z := by
    ext i
    exact mem_filter.trans (and_iff_right_of_imp fun hi => (mem_filter.mp hi).1)
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← sum_filter,he,swap,swap] at hh
  simp only [id_eq] at hh
  linarith [mass_lower h,middle_sum h,h.live]

lemma single (n : ℕ) : simple (roots n n) := by
  intro l
  have hs : roots n n l ⊆ {n%l} := by
    by_cases hl : l=0
    · subst l
      intro a ha
      simpa [roots,third] using (mem_erase.mp ha).2
    have ht : third n n l = 0 := by
      unfold third
      rw [Nat.add_sub_of_le (Nat.mod_lt n (by omega : 0<l)).le,Nat.mod_self]
    intro a ha
    simp [roots,ht] at ha ⊢
    grind
  exact (card_le_card hs).trans (by simp)

def P4 (n z p : ℕ) : Prop :=
  p.Prime ∧ 1 < n-p ∧ (∀ l : ℕ, l.Prime → l ≤ z → ¬l ∣ n-p) ∧
  (n-p).primeFactorsList.length ≤ 4

theorem supply :
    ∀ᶠ z : ℕ in atTop, ∀ u v n : ℕ, z^53 ≤ u → u < v → v ≤ 32*(v-u) →
      v+1 < n → n < z^54 → Even n →
      ∃ A : Finset ℕ, (∀ p ∈ A, u < p ∧ p ≤ v ∧ P4 n z p) ∧
        (v:ℝ)-u ≤ 3000*log z*log v*A.card := by
  filter_upwards [fits,eventually_ge_atTop (16:ℕ)] with z hh hz u v n hs hv len hN hu he
  let X := model u v z (roots n n)
  have h0 : n%2=0 := Nat.mod_eq_zero_of_dvd (even_iff_two_dvd.mp he)
  obtain ⟨h,sq⟩ := hh u v hs hv len (by omega) _ (single n)
    (works h0 h0 (Or.inr rfl) u v _ _)
  have hdata (i : ℕ) (hi : i ∈ kept X z) :
      u < i ∧ i ≤ v ∧ i.Prime ∧ X.f i = log i := by
    obtain ⟨h1,h2,_⟩ := mem_filter.mp hi
    have h3 : i < v+1 := mem_range.mp (mem_filter.mp h1).1
    change 0 < intervalWeight u i at h2
    change u < i ∧ i ≤ v ∧ i.Prime ∧ intervalWeight u i = log i
    unfold intervalWeight at *
    split at h2
    · rename_i h4
      exact ⟨h4.1,by omega,h4.2,ite_eq_left h4⟩
    exact False.elim (lt_irrefl _ h2)
  refine ⟨kept X z,?_,?_⟩
  · intro p hp
    obtain ⟨hl,hr,hpr,_⟩ := hdata _ hp
    obtain ⟨h1,_,h2,h3⟩ := mem_filter.mp hp
    have hmiss : ∀ l∈z.primesLE, p%l ∉ roots n n l := (mem_filter.mp h1).2.2
    have detect (d : ℕ) (hd : 1<d) (hl' : d ≤ z^36) (hdiv : d ∣ n-p) :
        p%d ∈ roots n n d := by
      have hdp : d < p := hl'.trans_lt ((Nat.pow_le_pow_right (by omega)
        (by decide : 36≤53)).trans_lt (hs.trans_lt hl))
      have hne : p%d ≠ 0 := by
        intro hh'
        have := (hpr.dvd_iff_eq (by omega : d≠1)).mp (Nat.dvd_of_mod_eq_zero hh')
        omega
      have hm := (Nat.modEq_zero_iff_dvd.mpr hdiv).add_left p
      rw [Nat.add_sub_of_le (by omega : p≤n),add_zero] at hm
      exact mem_erase.mpr ⟨hne,mem_insert.mpr (Or.inl hm.symm)⟩
    refine ⟨hl,hr,hpr,by omega,?_,tally4 (by omega) (by omega) (by omega)
      hmiss h2 h3 detect⟩
    intro l hl' hle hd
    exact hmiss l (Nat.mem_primesLE.mpr ⟨hle,hl'⟩) (detect l hl'.one_lt
      (hle.trans (Nat.le_self_pow (by decide : (36:ℕ)≠0) z)) hd)
  have hl : 0 < log z := log_pos (by exact_mod_cast (show 1<z by omega))
  have hv' : (u:ℝ) < v := by exact_mod_cast hv
  have hfl : 1/(24*log z) ≤ gain X z.primesLE :=
    strong_floor (single n) hz (fun l hi => h.good.1 l (mid_sub (by omega) hi))
  have hh' : (v:ℝ)-u ≤ (24*log z)*mass0 X z := by
    change (v:ℝ)-u ≤ (24*log z) * (((v:ℝ)-u) / (Nat.totient 1:ℝ) * gain X z.primesLE)
    rw [Nat.totient_one,Nat.cast_one,div_one]
    rw [div_le_iff₀ (by positivity)] at hfl
    linarith [mul_le_mul_of_nonneg_left hfl (sub_nonneg.mpr hv'.le)]
  have hs' : ∑ i∈kept X z, X.f i ≤ (kept X z).card*log v := by
    refine (sum_le_sum (g:=fun _ => log v) ?_).trans_eq (by simp)
    intro i hi
    obtain ⟨_,hi',hp,he'⟩ := hdata i hi
    rw [he']
    exact Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hi')
  have hx : mass0 X z ≤ 125 * ∑ i∈kept X z, X.f i := retain h sq
  exact hh'.trans ((mul_le_mul_of_nonneg_left
    (hx.trans (mul_le_mul_of_nonneg_left hs' (by norm_num))) (by positivity : 0 ≤ 24*log z)).trans_eq (by ring))
#print axioms supply
end
end Barycenter.BV.Dynamic
