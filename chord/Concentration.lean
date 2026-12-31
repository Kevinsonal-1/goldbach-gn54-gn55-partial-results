import Chord

set_option autoImplicit false
noncomputable section

namespace Chord
open Finset

def bucket (d v : ℕ) (C : Finset ℕ) (j : ℕ) :=
  C.filter fun p => L d p ≠ v ∧ R d p ≠ v ∧ R d p = j

def xmass (d v : ℕ) (C S : Finset ℕ) (j : ℕ) :=
  ((bucket d v C j).filter fun p => L d p ∈ S).card

def ymass (d v : ℕ) (C S : Finset ℕ) (j : ℕ) :=
  ((bucket d v C j).filter fun p => L d p ∉ S).card

def price (d v : ℕ) (C S : Finset ℕ) :=
  ∑ j ∈ Ico d (2*d), min (xmass d v C S j) (ymass d v C S j)

def SplitRows (d v : ℕ) (S : Finset ℕ) : Prop :=
  (∃ a < d, a ≠ v ∧ a ∈ S) ∧ (∃ b < d, b ≠ v ∧ b ∉ S)

def SafeCol (d v : ℕ) (C : Finset ℕ) : Prop :=
  ∀ j, d ≤ j → j < 2*d → j ≠ v → d < 2 * col d C j v

lemma crossing_count {d : ℕ} (hd : 0 < d) (v : ℕ) (C S T : Finset ℕ)
    (he : ∀ i < d, i ∈ T ↔ i ∈ S) :
    (crossing d v T C).card = ∑ j ∈ Ico d (2*d),
      if j ∈ T then ymass d v C S j else xmass d v C S j := by
  have hf := sum_fiberwise_of_maps_to (s := crossing d v T C) (g := R d)
    (t := Ico d (2*d)) (fun p _ => mem_Ico.mpr ⟨R_ge d p,R_lt hd p⟩)
    (fun _ => (1:ℕ))
  simp only [sum_const,smul_eq_mul,mul_one] at hf
  rw [← hf]
  apply sum_congr rfl
  intro j _
  split
  · rename_i hj
    unfold ymass
    apply congrArg card
    ext p
    simp only [crossing,bucket,mem_filter,he _ (L_lt hd p)]
    by_cases h : R d p = j <;> simp [h,hj,and_assoc]
  · rename_i hj
    unfold xmass
    apply congrArg card
    ext p
    simp only [crossing,bucket,mem_filter,he _ (L_lt hd p)]
    by_cases h : R d p = j <;> simp [h,hj,and_assoc]

lemma price_le_crossing {d : ℕ} (hd : 0 < d) (v : ℕ) (C S : Finset ℕ) :
    price d v C S ≤ (crossing d v S C).card := by
  rw [crossing_count hd v C S S (fun _ _ => Iff.rfl)]
  apply sum_le_sum
  intro j _
  split
  · exact min_le_right _ _
  · exact min_le_left _ _

lemma price_attained {d : ℕ} (hd : 0 < d) (v : ℕ) (C S : Finset ℕ) :
    ∃ T : Finset ℕ, (∀ i < d, i ∈ T ↔ i ∈ S) ∧
      (crossing d v T C).card = price d v C S := by
  let T := ((range d) ∩ S) ∪ ((Ico d (2*d)).filter fun j => ymass d v C S j ≤ xmass d v C S j)
  have ht : ∀ i < d, i ∈ T ↔ i ∈ S := by
    intro i hi
    simp [T,hi,not_le.mpr hi]
  refine ⟨T,ht,?_⟩
  rw [crossing_count hd v C S T ht]
  apply sum_congr rfl
  intro j hj
  have hjd := (mem_Ico.mp hj).1
  have hm : j ∈ T ↔ ymass d v C S j ≤ xmass d v C S j := by
    simp only [T,mem_union,mem_inter,mem_range,mem_filter,hj,not_lt.mpr hjd,
      false_and,true_and,false_or]
  split
  · rename_i h
    exact (min_eq_right (hm.mp h)).symm
  · rename_i h
    exact (min_eq_left (le_of_not_ge (mt hm.mpr h))).symm

lemma safeCol_of_cuts {d v : ℕ} {C : Finset ℕ} (hd : 2 ≤ d) (hc : Cuts d C)
    (hv : v < 2*d) : SafeCol d v C := by
  intro j hj hj' hjv
  have h := hc v hv {j} j hj' hjv (mem_singleton_self _)
    (if v = 0 then 1 else 0) (by split <;> omega) (by split <;> omega)
    (by rw [mem_singleton]; split <;> omega)
  apply h.trans_le
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro p hp
  obtain ⟨hp',hl,_,hne⟩ := mem_filter.mp hp
  have hl' : L d p ≠ j := by have := L_lt (by omega : 0 < d) p; omega
  simp [hl'] at hne
  exact mem_filter.mpr ⟨hp',hne,hl⟩

theorem cuts_iff_price {d : ℕ} {C : Finset ℕ} (hd : 2 ≤ d) :
    Cuts d C ↔ ∀ v < 2*d, SafeCol d v C ∧
      ∀ S, SplitRows d v S → d < 2*price d v C S := by
  constructor
  · intro hc v hv
    refine ⟨safeCol_of_cuts hd hc hv,?_⟩
    rintro S ⟨⟨a,ha,hav,has⟩,⟨b,hb,hbv,hbs⟩⟩
    obtain ⟨T,ht,hp⟩ := price_attained (by omega : 0 < d) v C S
    rw [← hp]
    exact hc v hv T a (by omega) hav ((ht a ha).mpr has) b (by omega) hbv
      (mt (ht b hb).mp hbs)
  · intro h v hv S x hx hxv hxs y hy hyv hys
    obtain ⟨hq,hp⟩ := h v hv
    by_cases h1 : ∃ a < d, a ≠ v ∧ a ∈ S
    · by_cases h2 : ∃ b < d, b ≠ v ∧ b ∉ S
      · exact (hp S ⟨h1,h2⟩).trans_le (Nat.mul_le_mul_left _
          (price_le_crossing (by omega) v C S))
      · have hdy : d ≤ y := le_of_not_gt (fun hlt => h2 ⟨y,hlt,hyv,hys⟩)
        apply (hq y hdy hy hyv).trans_le
        exact Nat.mul_le_mul_left _ (col_lower (by omega) hyv fun i hi hiv he =>
          h2 ⟨i,hi,hiv,fun his => hys (he.mp his)⟩)
    · have hdx : d ≤ x := le_of_not_gt (fun hlt => h1 ⟨x,hlt,hxv,hxs⟩)
      apply (hq x hdx hx hxv).trans_le
      exact Nat.mul_le_mul_left _ (col_lower (by omega) hxv fun i hi hiv he =>
        h1 ⟨i,hi,hiv,he.mpr hxs⟩)
#print axioms cuts_iff_price


def total (d v : ℕ) (C : Finset ℕ) : ℝ :=
  ∑ j ∈ Ico d (2*d), ((bucket d v C j).card : ℝ)

def side (d v : ℕ) (C S : Finset ℕ) : ℝ :=
  ∑ j ∈ Ico d (2*d), (xmass d v C S j : ℝ)

def blur (d v : ℕ) (C S : Finset ℕ) : ℝ :=
  ∑ j ∈ Ico d (2*d), ((xmass d v C S j : ℝ) * ymass d v C S j /
    (bucket d v C j).card)

lemma column_sum (d v : ℕ) (C S : Finset ℕ) (j : ℕ) :
    (xmass d v C S j : ℝ) + ymass d v C S j = (bucket d v C j).card := by
  exact_mod_cast card_filter_add_card_filter_not (s := bucket d v C j) (fun p => L d p ∈ S)

lemma tangent_bound (M b x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    M^2 * (x*y/(x+y)) ≤ (M^2 - 2*M*b) * min x y + b^2 * (x+y) := by
  rcases (add_nonneg hx hy).eq_or_lt with h|h
  · have hx' : x = 0 := by linarith
    have hy' : y = 0 := by linarith
    simp [hx',hy']
  rw [← mul_div_assoc,div_le_iff₀ h]
  rcases le_total x y with hxy|hyx
  · rw [min_eq_left hxy]
    nlinarith only [sq_nonneg (M*x-b*(x+y))]
  · rw [min_eq_right hyx]
    nlinarith only [sq_nonneg (M*y-b*(x+y))]

lemma failure_blur {d v : ℕ} {C S : Finset ℕ} {b : ℝ}
    (hp : (price d v C S : ℝ) ≤ b) (hm : 2*b ≤ total d v C) (hm' : 0 < total d v C) :
    total d v C * blur d v C S ≤ b*(total d v C - b) := by
  let M := total d v C
  have haux : M^2 * blur d v C S ≤ (M^2-2*M*b) * (price d v C S : ℝ) + b^2 * M := by
    change M^2 * blur d v C S ≤ (M^2-2*M*b) * (price d v C S : ℝ) + b^2 * total d v C
    unfold blur price total
    rw [Nat.cast_sum,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro j _
    rw [Nat.cast_min,← column_sum d v C S j]
    exact tangent_bound M b _ _ (by positivity) (by positivity)
  have hk : 0 ≤ M^2 - 2*M*b := by
    change 2*b ≤ M at hm
    change 0 < M at hm'
    nlinarith
  have hstep := haux.trans (add_le_add_left (mul_le_mul_of_nonneg_left hp hk) _)
  apply le_of_mul_le_mul_left _ hm'
  change M * (M * blur d v C S) ≤ M * (b*(M-b))
  linarith


def forced (d v : ℕ) (C : Finset ℕ) (a b : ℕ) : Prop :=
  a < d ∧ b < d ∧ a ≠ v ∧ b ≠ v ∧ d < 2 * overlap d C a b v

def Flat (d v : ℕ) (C : Finset ℕ) (g : ℕ → ℝ) : Prop :=
  ∀ a b, forced d v C a b → g a = g b

def mark (S : Finset ℕ) (a : ℕ) : ℝ := if a ∈ S then 1 else 0

lemma failure_flat {d v : ℕ} {C S : Finset ℕ} (hd : 0 < d)
    (h : 2*price d v C S ≤ d) : Flat d v C (mark S) := by
  intro a b hab
  obtain ⟨ha,hb,hav,hbv,hw⟩ := hab
  obtain ⟨T,ht,hp⟩ := price_attained hd v C S
  have hs : overlap d C a b v = overlap d C b a v := by
    unfold overlap
    exact sum_congr rfl fun _ _ => min_comm _ _
  unfold mark
  split <;> split
  · rfl
  · rename_i h1 h2
    have := overlap_lower (d := d) (C := C) hav hbv ((ht a ha).mpr h1) (mt (ht b hb).mp h2)
    omega
  · rename_i h1 h2
    have := overlap_lower (d := d) (C := C) hbv hav ((ht b hb).mpr h2) (mt (ht a ha).mp h1)
    omega
  · rfl

def rowSum (d v : ℕ) (C : Finset ℕ) (g : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ p ∈ bucket d v C j, g (L d p)

def within (d v : ℕ) (C : Finset ℕ) (g : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Ico d (2*d), (rowSum d v C (fun a => (g a)^2) j -
    (rowSum d v C g j)^2 / (bucket d v C j).card)

def spread (d v : ℕ) (C : Finset ℕ) (g : ℕ → ℝ) : ℝ :=
  total d v C * (∑ j ∈ Ico d (2*d), rowSum d v C (fun a => (g a)^2) j) -
  (∑ j ∈ Ico d (2*d), rowSum d v C g j)^2

def Gap (d v : ℕ) (C : Finset ℕ) (κ : ℝ) : Prop :=
  ∀ g, Flat d v C g → κ * spread d v C g ≤ total d v C * within d v C g

lemma markSum (d v : ℕ) (C S : Finset ℕ) (j : ℕ) :
    rowSum d v C (mark S) j = (xmass d v C S j : ℝ) := by
  unfold rowSum mark xmass
  rw [← sum_filter]
  simp

lemma mark_sq (S : Finset ℕ) : (fun a => (mark S a)^2) = mark S := by
  funext i
  unfold mark
  split <;> simp

lemma mark_spread (d v : ℕ) (C S : Finset ℕ) :
    spread d v C (mark S) = side d v C S * (total d v C - side d v C S) := by
  simp only [spread,mark_sq,markSum,side]
  ring

lemma mark_within (d v : ℕ) (C S : Finset ℕ) :
    within d v C (mark S) = blur d v C S := by
  simp only [within,mark_sq,markSum,blur]
  apply sum_congr rfl
  intro j _
  rw [← column_sum d v C S j]
  have hc : (0:ℝ) ≤ xmass d v C S j := by positivity
  have hy : (0:ℝ) ≤ ymass d v C S j := by positivity
  rcases (add_nonneg hc hy).eq_or_lt with h|h
  · have h0 : (xmass d v C S j : ℝ) = 0 := by linarith
    simp [h0]
  field_simp
  ring


def budget (d : ℕ) : ℝ := ((d/2 : ℕ) : ℝ)

def Thin (d v : ℕ) (C S : Finset ℕ) (κ : ℝ) : Prop :=
  Flat d v C (mark S) ∧
  κ * (side d v C S * (total d v C - side d v C S)) ≤
    budget d * (total d v C - budget d)

theorem failure_thin {d v : ℕ} {C S : Finset ℕ} {κ : ℝ} (hd : 0 < d)
    (hm : 2 * budget d < total d v C) (hg : Gap d v C κ)
    (h : 2*price d v C S ≤ d) : Thin d v C S κ := by
  have hf := failure_flat hd h
  refine ⟨hf,?_⟩
  have hb : (price d v C S : ℝ) ≤ budget d := by
    unfold budget
    exact_mod_cast (show price d v C S ≤ d/2 by omega)
  have hm' : 0 < total d v C := lt_of_le_of_lt (by unfold budget; positivity) hm
  have hw := hg _ hf
  rw [mark_spread,mark_within] at hw
  exact hw.trans (failure_blur hb hm.le hm')

theorem cuts_iff_thin {d : ℕ} {C : Finset ℕ} (hd : 2 ≤ d) (κ : ℕ → ℝ)
    (hm : ∀ v < 2*d, 2 * budget d < total d v C)
    (hg : ∀ v < 2*d, Gap d v C (κ v)) :
    Cuts d C ↔ ∀ v < 2*d, SafeCol d v C ∧
      ∀ S, SplitRows d v S → Thin d v C S (κ v) → d < 2*price d v C S := by
  rw [cuts_iff_price hd]
  constructor
  · intro h v hv
    exact ⟨(h v hv).1, fun S hs _ => (h v hv).2 S hs⟩
  · intro h v hv
    refine ⟨(h v hv).1,?_⟩
    intro S hs
    by_contra! hbad
    exact hbad.not_gt ((h v hv).2 S hs (failure_thin (by omega) (hm v hv) (hg v hv) hbad))

theorem original_iff_thin (κ : ℕ → ℕ → ℝ)
    (hm : ∀ n, 65536 ≤ n → Even n → ∀ v < 2*dim n,
      2 * budget (dim n) < total (dim n) v (labels n))
    (hg : ∀ n, 65536 ≤ n → Even n → ∀ v < 2*dim n,
      Gap (dim n) v (labels n) (κ n v)) :
    Original ↔ ∀ n, 65536 ≤ n → Even n → ∀ v < 2*dim n, SafeCol (dim n) v (labels n) ∧
      ∀ S, SplitRows (dim n) v S → Thin (dim n) v (labels n) S (κ n v) →
        dim n < 2*price (dim n) v (labels n) S := by
  rw [original_iff_arithmetic]
  unfold Arithmetic
  apply forall_congr'
  intro n
  apply forall_congr'
  intro hn
  apply forall_congr'
  intro he
  exact cuts_iff_thin (le_trans (by decide : 2 ≤ 16) (dim_ge hn))
    (κ n) (hm n hn he) (hg n hn he)
#print axioms original_iff_thin


lemma safe_total {d v : ℕ} {C : Finset ℕ} (hd : 16 ≤ d)
    (hq : SafeCol d v C) : 15*(budget d + 1) ≤ total d v C := by
  let J := (Ico d (2*d)).erase v
  have hc : 15 ≤ J.card := by
    unfold J
    rw [card_erase_eq_ite,Nat.card_Ico]
    split <;> omega
  have hcr : (15:ℝ) ≤ J.card := by exact_mod_cast hc
  have hsub : J ⊆ Ico d (2*d) := erase_subset _ _
  calc
    _ ≤ (J.card : ℝ) * (budget d + 1) :=
      mul_le_mul_of_nonneg_right hcr (by unfold budget; positivity)
    _ = ∑ _j ∈ J, (budget d + 1) := by simp [mul_add]
    _ ≤ ∑ j ∈ J, ((bucket d v C j).card : ℝ) := by
      apply sum_le_sum
      intro j hj
      obtain ⟨hjv,hj'⟩ := mem_erase.mp hj
      obtain ⟨hj1,hj2⟩ := mem_Ico.mp hj'
      have he : col d C j v = (bucket d v C j).card := by
        apply congrArg card
        ext p
        simp only [bucket,mem_filter]
        by_cases h : R d p = j <;> simp [h,hjv]
      have ht := hq j hj1 hj2 hjv
      rw [he] at ht
      unfold budget
      exact_mod_cast (show d/2+1 ≤ (bucket d v C j).card by omega)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)

lemma small_side {a M b κ : ℝ} (hb : 0 ≤ b) (hm : 15*(b+1) ≤ M)
    (hk : 7/13 ≤ κ) (he : κ * (a*(M-a)) ≤ b*(M-b)) :
    a < 2*(b+1) ∨ M-a < 2*(b+1) := by
  by_contra! hn
  obtain ⟨ha,hc⟩ := hn
  have hprod : 2*(b+1)*(M-2*(b+1)) ≤ a*(M-a) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hc)]
  have ha' : 0 ≤ a := by linarith
  have hc' : 0 ≤ M-a := by linarith
  have hstep := mul_le_mul_of_nonneg_right hk (mul_nonneg ha' hc')
  have hq := mul_nonneg (sub_nonneg.mpr hm) (show 0 ≤ b+14 by linarith)
  nlinarith only [hstep,hprod,he,hq,hb]

def LocalRows (d v : ℕ) (C : Finset ℕ) : Prop :=
  ∀ a < d, a ≠ v → d < 2*price d v C {a}

lemma localRows_of_price {d v : ℕ} {C : Finset ℕ} (hd : 3 ≤ d)
    (h : ∀ S, SplitRows d v S → d < 2*price d v C S) : LocalRows d v C := by
  intro a ha hav
  refine h {a} ⟨⟨a,ha,hav,mem_singleton_self _⟩,?_⟩
  by_cases h0 : 0 ≠ v ∧ 0 ≠ a
  · exact ⟨0,by omega,h0.1,by simpa using h0.2⟩
  by_cases h1 : 1 ≠ v ∧ 1 ≠ a
  · exact ⟨1,by omega,h1.1,by simpa using h1.2⟩
  exact ⟨2,by omega,by omega,by rw [mem_singleton]; omega⟩

lemma local_side {d v a : ℕ} {C : Finset ℕ} (hl : LocalRows d v C)
    (ha : a < d) (hav : a ≠ v) :
    budget d + 1 ≤ side d v C {a} := by
  have h := hl a ha hav
  have h1 : budget d + 1 ≤ (price d v C {a} : ℝ) := by
    unfold budget
    exact_mod_cast (show d/2+1 ≤ price d v C {a} by omega)
  apply h1.trans
  unfold price side
  rw [Nat.cast_sum]
  apply sum_le_sum
  intro j _
  exact Nat.cast_le.mpr (min_le_left _ _)

lemma two_side {d v a b : ℕ} {C S : Finset ℕ} (hl : LocalRows d v C)
    (ha : a < d) (hav : a ≠ v) (has : a ∈ S)
    (hb : b < d) (hbv : b ≠ v) (hbs : b ∈ S) (hab : a ≠ b) :
    2*(budget d + 1) ≤ side d v C S := by
  rw [two_mul]
  apply (add_le_add (local_side hl ha hav) (local_side hl hb hbv)).trans
  unfold side
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro j _
  rw [← Nat.cast_add,Nat.cast_le]
  unfold xmass
  have hdis : Disjoint ((bucket d v C j).filter fun p => L d p ∈ ({a} : Finset ℕ))
      ((bucket d v C j).filter fun p => L d p ∈ ({b} : Finset ℕ)) := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    exact hab ((mem_singleton.mp (mem_filter.mp hp).2).symm.trans
      (mem_singleton.mp (mem_filter.mp hp').2))
  rw [← card_union_of_disjoint hdis]
  apply card_le_card
  intro p hp
  rcases mem_union.mp hp with hp|hp
  · obtain ⟨hp',he⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hp',(mem_singleton.mp he).symm ▸ has⟩
  · obtain ⟨hp',he⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hp',(mem_singleton.mp he).symm ▸ hbs⟩


lemma single_price {d v : ℕ} {C S : Finset ℕ} (hd : 0 < d)
    (hl : LocalRows d v C) (ha : ∃ a < d, a ≠ v ∧ a ∈ S)
    (hs : side d v C S < 2*(budget d + 1)) :
    d < 2*price d v C S := by
  obtain ⟨a,ha,hav,has⟩ := ha
  have hiff : ∀ p ∈ C, L d p ≠ v → (L d p ∈ S ↔ L d p ∈ ({a} : Finset ℕ)) := by
    intro p _ hpv
    rw [mem_singleton]
    constructor
    · intro hp
      by_contra h
      exact hs.not_ge (two_side hl ha hav has (L_lt hd p) hpv hp (Ne.symm h))
    · intro e
      exact e.symm ▸ has
  have he : price d v C S = price d v C {a} := by
    apply sum_congr rfl
    intro j _
    have hx : xmass d v C S j = xmass d v C {a} j := by
      apply congrArg card
      ext p
      simp only [mem_filter]
      exact and_congr_right fun hp => hiff p (mem_filter.mp hp).1 (mem_filter.mp hp).2.1
    have hy : ymass d v C S j = ymass d v C {a} j := by
      apply congrArg card
      ext p
      simp only [mem_filter]
      exact and_congr_right fun hp => not_congr
        (hiff p (mem_filter.mp hp).1 (mem_filter.mp hp).2.1)
    rw [hx,hy]
  rw [he]
  exact hl a ha hav

lemma flip_rows {d : ℕ} (hd : 0 < d) (v : ℕ) (C S : Finset ℕ) :
    side d v C (range d \ S) = total d v C - side d v C S ∧
    price d v C (range d \ S) = price d v C S := by
  have hx : ∀ j, xmass d v C (range d \ S) j = ymass d v C S j := by
    intro j
    apply congrArg card
    ext p
    simp [L_lt hd p]
  have hy : ∀ j, ymass d v C (range d \ S) j = xmass d v C S j := by
    intro j
    apply congrArg card
    ext p
    simp [L_lt hd p]
  constructor
  · unfold side total
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    rw [hx,← column_sum d v C S j]
    ring
  · apply sum_congr rfl
    intro j _
    rw [hx,hy,min_comm]

theorem local_exclusion {d v : ℕ} {C S : Finset ℕ} {κ : ℝ} (hd : 16 ≤ d)
    (hq : SafeCol d v C) (hl : LocalRows d v C) (hs : SplitRows d v S)
    (hk : 7/13 ≤ κ) (hg : Gap d v C κ) :
    d < 2*price d v C S := by
  by_contra! h
  have ht := safe_total hd hq
  have hb : 0 ≤ budget d := by unfold budget; positivity
  have he := failure_thin (by omega) (by linarith : 2*budget d < total d v C) hg h
  rcases small_side hb ht hk he.2 with hx|hy
  · exact h.not_gt (single_price (by omega) hl hs.1 hx)
  · obtain ⟨a,ha,hav,has⟩ := hs.2
    obtain ⟨h1,h2⟩ := flip_rows (by omega : 0 < d) v C S
    rw [← h1] at hy
    rw [← h2] at h
    exact h.not_gt (single_price (by omega) hl
      ⟨a,ha,hav,mem_sdiff.mpr ⟨mem_range.mpr ha,has⟩⟩ hy)


theorem cuts_of_local {d : ℕ} {C : Finset ℕ} (hd : 16 ≤ d)
    (h : ∀ v < 2*d, SafeCol d v C ∧ LocalRows d v C ∧ Gap d v C (7/13)) :
    Cuts d C := by
  apply (cuts_iff_price (by omega : 2 ≤ d)).mpr
  intro v hv
  obtain ⟨hq,hl,hg⟩ := h v hv
  exact ⟨hq,fun _ hs => local_exclusion hd hq hl hs le_rfl hg⟩

theorem original_of_local
    (h : ∀ n, 65536 ≤ n → Even n → ∀ v < 2*dim n,
      SafeCol (dim n) v (labels n) ∧ LocalRows (dim n) v (labels n) ∧
        Gap (dim n) v (labels n) (7/13)) : Original :=
  original_iff_arithmetic.mpr fun n hn he => cuts_of_local (dim_ge hn) (h n hn he)

def Concentrated (d v : ℕ) (C S : Finset ℕ) : Prop :=
  SplitRows d v S ∧ 2*price d v C S ≤ d ∧ Flat d v C (mark S) ∧
    2*(budget d + 1) ≤ side d v C S ∧
    2*(budget d + 1) ≤ total d v C - side d v C S ∧
    total d v C * within d v C (mark S) ≤ budget d * (total d v C - budget d) ∧
    13 * (total d v C * within d v C (mark S)) < 7 * spread d v C (mark S)

theorem necessary_concentration {d v : ℕ} {C S : Finset ℕ} (hd : 16 ≤ d)
    (hq : SafeCol d v C) (hl : LocalRows d v C) (hs : SplitRows d v S)
    (h : 2*price d v C S ≤ d) : Concentrated d v C S := by
  have ht := safe_total hd hq
  have hb : 0 ≤ budget d := by unfold budget; positivity
  have hx : 2*(budget d + 1) ≤ side d v C S :=
    le_of_not_gt fun h' => h.not_gt (single_price (by omega) hl hs.1 h')
  have hy : 2*(budget d + 1) ≤ total d v C - side d v C S := by
    obtain ⟨a,ha,hav,has⟩ := hs.2
    obtain ⟨h1,h2⟩ := flip_rows (by omega : 0 < d) v C S
    rw [← h1]
    rw [← h2] at h
    exact le_of_not_gt fun h' => h.not_gt (single_price (by omega) hl
      ⟨a,ha,hav,mem_sdiff.mpr ⟨mem_range.mpr ha,has⟩⟩ h')
  have hblur : total d v C * within d v C (mark S) ≤ budget d * (total d v C - budget d) := by
    rw [mark_within]
    apply failure_blur _ (by linarith) (by linarith)
    unfold budget
    exact_mod_cast (show price d v C S ≤ d/2 by omega)
  refine ⟨hs,h,failure_flat (by omega) h,hx,hy,hblur,?_⟩
  rw [mark_spread]
  by_contra! h'
  have ha := small_side (a := side d v C S) hb ht (le_refl (7/13:ℝ)) (by linarith)
  exact ha.elim hx.not_gt hy.not_gt

theorem counterexample_structure (h : ¬ Original) :
    ∃ n, 65536 ≤ n ∧ Even n ∧ ∃ v < 2*dim n,
    ¬ SafeCol (dim n) v (labels n) ∨ ¬ LocalRows (dim n) v (labels n) ∨
    ∃ S, Concentrated (dim n) v (labels n) S := by
  rw [original_iff_arithmetic,Arithmetic] at h
  push Not at h
  obtain ⟨n,hn,he,hc⟩ := h
  have hd := dim_ge hn
  rw [cuts_iff_price (by omega : 2 ≤ dim n)] at hc
  by_contra! h'
  apply hc
  intro v hv
  obtain ⟨hq,hl,hnc⟩ := h' n hn he v hv
  refine ⟨hq,?_⟩
  intro S hs
  by_contra! hf
  exact hnc S (necessary_concentration hd hq hl hs hf)
#print axioms original_of_local
#print axioms counterexample_structure
end Chord


namespace Chord
open Finset

/-- The same lower profile works simultaneously for all cuts and erased vertices. -/
def PairFloor (d : ℕ) (C : Finset ℕ) (u : ℕ → ℕ) : Prop :=
  ∀ j, d ≤ j → j < 2*d → ∀ a < d, ∀ b < d, a ≠ b →
    u j ≤ cell d C a j + cell d C b j

lemma xmass_single {d v a j : ℕ} {C : Finset ℕ} (hav : a ≠ v) (hjv : j ≠ v) :
    xmass d v C {a} j = cell d C a j := by
  apply congrArg card
  ext p
  simp only [mem_filter,bucket,mem_singleton]
  by_cases ha : L d p = a <;> by_cases hj : R d p = j <;> simp [ha,hj,hav,hjv]

lemma heavy_pair {d v : ℕ} {C S : Finset ℕ} (hd : 0 < d)
    (hl : LocalRows d v C) (ha : ∃ a < d, a ≠ v ∧ a ∈ S)
    (hbad : 2 * price d v C S ≤ d) :
    ∃ a < d, ∃ b < d, a ≠ v ∧ b ≠ v ∧ a ≠ b ∧ a ∈ S ∧ b ∈ S := by
  obtain ⟨a,ha,hav,has⟩ := ha
  by_contra! hn
  have he : price d v C S = price d v C {a} := by
    have hiff : ∀ p ∈ C, L d p ≠ v → (L d p ∈ S ↔ L d p ∈ ({a} : Finset ℕ)) := by
      intro p _ hpv
      rw [mem_singleton]
      constructor
      · intro hp
        by_contra h
        exact hn a ha _ (L_lt hd p) hav hpv (Ne.symm h) has hp
      · intro e
        exact e.symm ▸ has
    apply sum_congr rfl
    intro j _
    have hx : xmass d v C S j = xmass d v C {a} j := by
      apply congrArg card
      ext p
      simp only [mem_filter]
      exact and_congr_right fun hp => hiff p (mem_filter.mp hp).1 (mem_filter.mp hp).2.1
    have hy : ymass d v C S j = ymass d v C {a} j := by
      apply congrArg card
      ext p
      simp only [mem_filter]
      exact and_congr_right fun hp => not_congr
        (hiff p (mem_filter.mp hp).1 (mem_filter.mp hp).2.1)
    rw [hx,hy]
  rw [he] at hbad
  exact hbad.not_gt (hl a ha hav)

lemma pair_xmass {d v j : ℕ} {C S : Finset ℕ} {u : ℕ → ℕ}
    (hd : 0 < d) (hl : LocalRows d v C) (ha : ∃ a < d, a ≠ v ∧ a ∈ S)
    (hbad : 2 * price d v C S ≤ d) (hf : PairFloor d C u)
    (hj : d ≤ j) (hj' : j < 2*d) (hjv : j ≠ v) : u j ≤ xmass d v C S j := by
  obtain ⟨a,ha,b,hb,hav,hbv,hab,has,hbs⟩ := heavy_pair hd hl ha hbad
  apply (hf j hj hj' a ha b hb hab).trans
  rw [← xmass_single hav hjv,← xmass_single hbv hjv]
  unfold xmass
  have hdis : Disjoint ((bucket d v C j).filter fun p => L d p ∈ ({a} : Finset ℕ))
      ((bucket d v C j).filter fun p => L d p ∈ ({b} : Finset ℕ)) := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    exact hab ((mem_singleton.mp (mem_filter.mp hp).2).symm.trans
      (mem_singleton.mp (mem_filter.mp hp').2))
  rw [← card_union_of_disjoint hdis]
  apply card_le_card
  intro p hp
  rcases mem_union.mp hp with hp|hp
  · obtain ⟨hp',he⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hp',(mem_singleton.mp he).symm ▸ has⟩
  · obtain ⟨hp',he⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hp',(mem_singleton.mp he).symm ▸ hbs⟩

theorem failure_floor {d v : ℕ} {C S : Finset ℕ} {u : ℕ → ℕ}
    (hd : 0 < d) (hl : LocalRows d v C) (hs : SplitRows d v S)
    (hbad : 2 * price d v C S ≤ d) (hf : PairFloor d C u) :
    2 * (∑ j ∈ (Ico d (2*d)).erase v, u j) ≤ d := by
  apply le_trans _ hbad
  apply Nat.mul_le_mul_left
  unfold price
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (erase_subset v (Ico d (2*d)))
    (fun _ _ _ => Nat.zero_le _))
  apply sum_le_sum
  intro j hj
  obtain ⟨hjv,hj⟩ := mem_erase.mp hj
  obtain ⟨hj,hj'⟩ := mem_Ico.mp hj
  apply le_min (pair_xmass hd hl hs.1 hbad hf hj hj' hjv)
  have hy : xmass d v C (range d \ S) j = ymass d v C S j := by
    apply congrArg card
    ext p
    simp [L_lt hd p]
  rw [← hy]
  obtain ⟨a,ha,hav,has⟩ := hs.2
  rw [← (flip_rows hd v C S).2] at hbad
  exact pair_xmass hd hl ⟨a,ha,hav,mem_sdiff.mpr ⟨mem_range.mpr ha,has⟩⟩ hbad hf hj hj' hjv

theorem original_of_floor (u : ℕ → ℕ → ℕ)
    (hf : ∀ n, 65536 ≤ n → Even n → PairFloor (dim n) (labels n) (u n))
    (h : ∀ n, 65536 ≤ n → Even n → ∀ v < 2*dim n,
      SafeCol (dim n) v (labels n) ∧ LocalRows (dim n) v (labels n) ∧
      dim n < 2 * (∑ j ∈ (Ico (dim n) (2*dim n)).erase v, u n j)) :
    Original := by
  apply original_iff_arithmetic.mpr
  intro n hn he
  have hd := dim_ge hn
  apply (cuts_iff_price (by omega : 2 ≤ dim n)).mpr
  intro v hv
  obtain ⟨hq,hl,hu⟩ := h n hn he v hv
  refine ⟨hq,?_⟩
  intro S hs
  by_contra! hbad
  exact hu.not_ge (failure_floor (by omega) hl hs hbad (hf n hn he))
#print axioms original_of_floor
end Chord

