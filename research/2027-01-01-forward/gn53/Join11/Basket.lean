import Rows
open Finset Real Filter GN53.Packets GN53.Packets.Slice Barycenter.BV Barycenter.Sifting
open scoped Classical ArithmeticFunction.vonMangoldt
noncomputable section
namespace GN53.ChenMean
set_option maxHeartbeats 2200000

def pack (k n t : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  ((Pool (top k n+1) 1 0 (roots n n) t.primesLE).filter (fun m => low k n < m)).sigma
    (cols (cut k))

def price (k n : ℕ) (L : ℝ) (P : Prop) (x : Σ _ : ℕ, ℕ) :=
  16 * (side k n L P (x.1 / x.2) * Λ x.2)

def tag (x : ℕ × ℕ) : Σ _ : ℕ, ℕ := ⟨x.1*x.2,x.2⟩

variable {k n t : ℕ} {L : ℝ} {P : Prop}

lemma keep_tag (hk : 2200 ≤ k) (hn : 2^k ≤ n) (hu : n < 2*2^k)
    (ht : t^4 < n) {x : ℕ × ℕ} (hx : x ∈ switched k n P) : tag x ∈ pack k n t := by
  obtain ⟨_,hm,hp,h₁,h₂,h₃⟩ := mem_filter.mp hx
  obtain ⟨h₄,h₅⟩ := support hk hn hu (broad hm) (range_mark hm).2.1 h₁

  have hl := (scale hk hn hu).1
  have hy := (scale hk hn hu).2.1
  have hi : 0 < x.1*x.2 := Nat.mul_pos (by omega) hp.pos
  refine mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ?_,?_,?_⟩,?_⟩,?_⟩
  · change x.1*x.2 < top k n+1
    unfold top
    omega
  · simp [Nat.ModEq,Nat.mod_one]
  · intro l hl'
    obtain ⟨hle,hpr⟩ := Nat.mem_primesLE.mp hl'
    have he : third n n l = 0 := by
      unfold third
      rw [Nat.add_sub_of_le (Nat.mod_lt n hpr.pos).le,Nat.mod_self]
    intro hb
    change x.1*x.2%l ∈ roots n n l at hb
    have hv := mem_erase.mp hb
    have eq : x.1*x.2%l = n%l := by
      simp [he] at hv
      grind
    have hd : ¬l ∣ n := fun h => hv.1 (eq.trans (Nat.mod_eq_zero_of_dvd h))
    exact h₃ l hpr hd ((Nat.pow_le_pow_left hle 4).trans_lt ht)
      ((Nat.modEq_iff_dvd' (by omega : x.1*x.2 ≤ n)).mp eq)
  · change low k n < x.1*x.2
    unfold low at *
    omega
  · change x.2 ∈ cols (cut k) (x.1*x.2)
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_left _ _,hi.ne'⟩,
      h₅,by rw [Nat.mul_div_cancel _ hp.pos]; exact h₄⟩

lemma tag_value (hk : 2200 ≤ k) (hn : 2^k ≤ n) (hu : n < 2*2^k)
    (hl : 0 ≤ L) {x : ℕ × ℕ} (hx : x ∈ switched k n P) : L ≤ price k n L P (tag x) := by
  obtain ⟨_,hm,hp,h₁,_⟩ := mem_filter.mp hx
  obtain ⟨h₄,h₅⟩ := support hk hn hu (broad hm) (range_mark hm).2.1 h₁
  have hg : floorJ k n x.1 ≤ x.2 := by
    apply max_le h₅.le
    have he := Nat.div_le_div_right (c:=x.1) h₁
    rw [Nat.mul_div_cancel_left _ (by omega : 0 < x.1)] at he
    exact he
  have hi : 0 < floorJ k n x.1 := lt_of_lt_of_le (by have := (scale hk hn hu).1; omega)
    (le_max_left _ _)
  have hg' := log_le_log (Nat.cast_pos.mpr hi) (Nat.cast_le.mpr hg)
  have hl' := (log_floorJ hk hn hu x.1).1
  change L ≤ 16*(side k n L P (x.1*x.2 / x.2)* Λ x.2)
  rw [Nat.mul_div_cancel _ hp.pos,side,ite_eq_left hm,ArithmeticFunction.vonMangoldt_apply_prime hp]
  field_simp
  exact mul_le_mul_of_nonneg_left hg' hl

lemma side_le (hk : 2200 ≤ k) (hn : 2^k ≤ n) (hu : n < 2*2^k)
    (ht : t^4 < n) (hl : 0 ≤ L) (hl' : L ≤ log n) (P : Prop) :
    L * (switched k n P).card ≤ ∑ x ∈ pack k n t, price k n L P x := by
  have inj : Set.InjOn tag (switched k n P) := by
    rintro ⟨i,j⟩ hi ⟨b,c⟩ _ h
    have hp := (mem_filter.mp hi).2.2.1.pos
    simp only [tag,Sigma.mk.injEq,heq_eq_eq] at h
    obtain ⟨he,rfl⟩ := h
    rw [Nat.eq_of_mul_eq_mul_right hp he]
  have sub : (switched k n P).image tag ⊆ pack k n t :=
    image_subset_iff.mpr fun _ hx => keep_tag hk hn hu ht hx
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=price k n L P) sub ?_)
  · rw [sum_image inj]
    simpa only [sum_const,nsmul_eq_mul,mul_comm L] using
      (sum_le_sum (s:=switched k n P) (f:=fun _ => L) (g:=fun x => price k n L P (tag x))
        (fun _ hx => tag_value hk hn hu hl hx))
  intro x _ _
  exact mul_nonneg (by norm_num) (mul_nonneg (side_small hk hn hu hl hl' P _).1
    ArithmeticFunction.vonMangoldt_nonneg)

lemma total_pack (k n t Q : ℕ) (L : ℝ) :
    ∑ m ∈ stock (chenData k n Q L) t, (chenData k n Q L).f m =
      (∑ x ∈ pack k n t, price k n L True x) + 2*(∑ x ∈ pack k n t, price k n L False x) := by
  change (∑ m ∈ Pool (top k n+1) 1 0 (roots n n) t.primesLE,
    16 * (if low k n < m then grain (coeff k n L) (cut k) m else 0)) = _
  simp only [mul_ite,mul_zero,←sum_filter]
  rw [mul_sum,←sum_add_distrib,pack,sum_sigma]
  apply sum_congr rfl
  intro i _
  rw [grain,mul_sum]
  apply sum_congr rfl
  intro j _
  simp only [price,coeff]
  ring

theorem second (hk : 2200 ≤ k) (hn : 2^k ≤ n) (hu : n < 2*2^k)
    (ht : t^4 < n) (hl : 0 ≤ L) (hl' : L ≤ log n) (Q : ℕ) :
    L * ((switched k n True).card + 2*((switched k n False).card:ℝ)) ≤
      ∑ m ∈ stock (chenData k n Q L) t, (chenData k n Q L).f m := by
  rw [total_pack]
  linarith only [side_le hk hn hu ht hl hl' True, side_le hk hn hu ht hl hl' False]

#print axioms keep_tag
#print axioms tag_value
#print axioms side_le
#print axioms total_pack
#print axioms second
end GN53.ChenMean
