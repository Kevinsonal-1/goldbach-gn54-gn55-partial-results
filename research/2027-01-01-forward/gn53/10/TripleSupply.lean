import Marks10
import Gain9
namespace Barycenter.BV.Dynamic.Rich
open Sifting Finset Real Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1024

lemma count_log {z : ℕ} (hz : 1 < z) (xs : List ℕ) (hp : 0 < xs.prod)
    (hd : (xs.filter (fun v => decide (v ≤ z^10))).Nodup) :
    (xs.length:ℝ)*10*log z ≤
      (∑ l∈(xs.filter (fun v => decide (v ≤ z^10))).toFinset, penalty z l)*log z +
      log xs.prod := by
  have hlog : 0 < log z := log_pos (by exact_mod_cast hz)
  induction xs with
  | nil => simp
  | cons l xs ih =>
    rw [List.prod_cons] at hp
    have hl : 0<l ∧ 0<xs.prod := ⟨Nat.pos_of_mul_pos_right hp,Nat.pos_of_mul_pos_left hp⟩
    have hl' : 0 < (l:ℝ) := by exact_mod_cast hl.1
    have hx : 0 < (xs.prod:ℝ) := by exact_mod_cast hl.2
    rw [List.length_cons,List.prod_cons,Nat.cast_mul,log_mul hl'.ne' hx.ne',Nat.cast_add,Nat.cast_one]
    by_cases hh : l ≤ z^10
    · simp only [List.filter_cons,decide_eq_true hh,ite_true,List.nodup_cons,List.toFinset_cons] at hd ⊢
      rw [sum_insert (by simpa only [List.mem_toFinset] using hd.1)]
      have he : penalty z l*log z = 10*log z-log l := by
        unfold penalty ratio
        rw [sub_mul,div_mul_cancel₀ _ hlog.ne']
      linarith only [he,ih hl.2 hd.2]
    · simp only [List.filter_cons,decide_eq_false hh,Bool.false_eq_true,ite_false] at hd ⊢
      have hi := log_le_log (by positivity : 0 < (z:ℝ)^10)
        (by exact_mod_cast (not_le.mp hh).le : (z:ℝ)^10 ≤ l)
      rw [log_pow,Nat.cast_ofNat] at hi
      linarith only [hi,ih hl.2 hd]

lemma tally3 {B : ℕ → Finset ℕ} {u x z : ℕ}
    (hz : 1 < z) (hu : 1 < u) (ht : u^10 < z^223)
    (miss : ∀ l ∈ z.primesLE, x%l ∉ B l)
    (few : price B z x < 177/10)
    (sqfree : ∀ l ∈ mediumSet z, x%(l*l) ∉ B (l*l))
    (detect : ∀ d : ℕ, 1 < d → d ≤ z^20 → d ∣ u → x%d ∈ B d) :
    u.primeFactorsList.length ≤ 3 := by
  let Y := z^10
  let xs := u.primeFactorsList
  let sm := xs.filter (fun v => decide (v ≤ Y))
  have hs : Y ≤ z^20 := Nat.pow_le_pow_right hz.le (by decide : 10 ≤ 20)
  have hband (l : ℕ) (hl : l ∈ sm) : l ∈ mediumSet z := by
    obtain ⟨hl,hle⟩ := List.mem_filter.mp hl
    have hp := Nat.prime_of_mem_primeFactorsList hl
    exact mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨of_decide_eq_true hle,hp⟩,fun h =>
      miss l h (detect l hp.one_lt ((of_decide_eq_true hle).trans hs) (Nat.dvd_of_mem_primeFactorsList hl))⟩
  have nd : sm.Nodup := by
    rw [List.nodup_iff_count_le_one]
    intro l
    by_cases h : l ∈ sm
    · have hp := Nat.prime_of_mem_primeFactorsList (List.mem_filter.mp h).1
      have hh := List.Sublist.count_le l (show sm.Sublist xs from List.filter_sublist)
      unfold xs at hh
      rw [Nat.primeFactorsList_count_eq] at hh
      by_contra! hbig
      have hdiv := (hp.pow_dvd_iff_le_factorization (by omega : u ≠ 0)).mpr
        (show 2 ≤ u.factorization l by omega)
      rw [sq] at hdiv
      have hm := (mid_info (hband l h)).2.2
      have hsq : l*l ≤ z^20 := by
        exact (Nat.mul_le_mul hm hm).trans_eq (by rw [← pow_add])
      have h₁ : 1 < l*l := by nlinarith [hp.two_le]
      exact sqfree l (hband l h) (detect (l*l) h₁ hsq hdiv)
    rw [List.count_eq_zero_of_not_mem h]; decide
  have sub : sm.toFinset ⊆ marks B z x id := by
    intro l h
    have hl := List.mem_toFinset.mp h
    have hi := (List.mem_filter.mp hl).1
    exact mem_filter.mpr ⟨hband l hl,detect l (Nat.prime_of_mem_primeFactorsList hi).one_lt
      ((mid_info (hband l hl)).2.2.trans hs) (Nat.dvd_of_mem_primeFactorsList hi)⟩
  have hpen : (∑ l∈sm.toFinset, penalty z l) ≤ price B z x := by
    refine sum_le_sum_of_subset_of_nonneg sub fun l hl _ => ?_
    obtain ⟨hp,_,hle⟩ := mid_info (mem_filter.mp hl).1
    exact sub_nonneg.mpr (ratio_bounds hz hp.pos hle).2
  have hprod : xs.prod = u := Nat.prod_primeFactorsList (by omega)
  have hh := count_log hz xs (by rw [hprod];omega) nd
  rw [hprod] at hh
  have hlog : 0 < log z := log_pos (by exact_mod_cast hz)
  have hi := log_le_log (by positivity : 0 < (u:ℝ)^10)
    (by exact_mod_cast ht.le : (u:ℝ)^10 ≤ (z:ℝ)^223)
  rw [log_pow,log_pow,Nat.cast_ofNat,Nat.cast_ofNat] at hi
  by_contra! hb
  have hx : (4:ℝ) ≤ xs.length := by exact_mod_cast (show 4 ≤ xs.length from hb)
  change (xs.length:ℝ)*10*log z ≤ (∑ l∈sm.toFinset, penalty z l)*log z + log u at hh
  linarith only [hh,hi,mul_le_mul_of_nonneg_right hx hlog.le,
    mul_lt_mul_of_pos_right (hpen.trans_lt few) hlog]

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

def P3 (n z p : ℕ) : Prop :=
  p.Prime ∧ 1 < n-p ∧ (∀ l : ℕ, l.Prime → l ≤ z → ¬l ∣ n-p) ∧
  (n-p).primeFactorsList.length ≤ 3

theorem supply :
    ∀ᶠ z : ℕ in atTop, ∀ u v n : ℕ, z^221 ≤ u^10 → u < v → v ≤ 32*(v-u) →
      v+1 < n → n^10 < z^223 → Even n →
      ∃ A : Finset ℕ, (∀ p ∈ A, u < p ∧ p ≤ v ∧ P3 n z p) ∧
        (v:ℝ)-u ≤ 1320*log z*log v*A.card := by
  filter_upwards [fits,eventually_ge_atTop (16:ℕ)] with z hh hz u v n hs hv len hN hu he
  let X := model u v z (roots n n)
  have h0 : n%2=0 := Nat.mod_eq_zero_of_dvd (even_iff_two_dvd.mp he)
  have hn : n ≤ z^23 := by
    apply le_of_pow_le_pow_left₀ (by decide : (10:ℕ)≠0) (Nat.zero_le _)
    rw [← pow_mul]
    exact hu.le.trans (Nat.pow_le_pow_right (by omega) (by decide : 223 ≤ 23*10))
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
    have detect (d : ℕ) (hd : 1<d) (hl' : d ≤ z^20) (hdiv : d ∣ n-p) :
        p%d ∈ roots n n d := by
      have hdp : d < p := hl'.trans_lt ((Nat.pow_le_pow_right (by omega)
        (by decide : 20≤22)).trans_lt ((near (by omega) hs).trans_lt hl))
      have hne : p%d ≠ 0 := by
        intro hh'
        have := (hpr.dvd_iff_eq (by omega : d≠1)).mp (Nat.dvd_of_mod_eq_zero hh')
        omega
      have hm := (Nat.modEq_zero_iff_dvd.mpr hdiv).add_left p
      rw [Nat.add_sub_of_le (by omega : p≤n),add_zero] at hm
      exact mem_erase.mpr ⟨hne,mem_insert.mpr (Or.inl hm.symm)⟩
    refine ⟨hl,hr,hpr,by omega,?_,tally3 (by omega) (by omega) ((Nat.pow_le_pow_left (Nat.sub_le n p) 10).trans_lt hu)
      hmiss h2 h3 detect⟩
    intro l hl' hle hd
    exact hmiss l (Nat.mem_primesLE.mpr ⟨hle,hl'⟩) (detect l hl'.one_lt
      (hle.trans (Nat.le_self_pow (by decide : (20:ℕ)≠0) z)) hd)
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
  have hx : mass0 X z ≤ 55 * ∑ i∈kept X z, X.f i := retain h sq
  exact hh'.trans ((mul_le_mul_of_nonneg_left
    (hx.trans (mul_le_mul_of_nonneg_left hs' (by norm_num))) (by positivity : 0 ≤ 24*log z)).trans_eq (by ring))
#print axioms supply
end
end Barycenter.BV.Dynamic.Rich
