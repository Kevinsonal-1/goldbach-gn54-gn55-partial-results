import Mathlib
namespace CurvatureBulk
open Finset
open scoped Classical
noncomputable section
/- The point, motion and chain definitions and motion lemma are from our Same.lean. -/
abbrev Seq := ℕ → ℕ
abbrev Pair := ℕ × ℕ
def node (N n x : ℕ) := 5 ≤ x ∧ x < N/2 ∧ Nat.Prime x ∧ Nat.Prime (n-x)
def bend (k x y z : ℕ) := ∃ r ∈ Finset.Icc 2 (k^2), Nat.Prime r ∧ x+z = 2*y+6*r
def edge (k N n x y z : ℕ) :=
  node N n x ∧ node N n y ∧ node N n z ∧ x < y ∧ y < z ∧ bend k x y z
def chain (k N n d : ℕ) (f : Seq) :=
  ∀ i < d, edge k N n (f i) (f (i+1)) (f (i+2))
def pair (f : Seq) (i : ℕ) := (f i,f (i+1))
def gap (f : Seq) (i : ℕ) := f (i+1)-f i
variable {k N n d a b i : ℕ} {f g : Seq}

theorem motion (hf : chain k N n d f) (h : i+a ≤ d) :
    ∃ u v : ℕ, u ≤ k^2*a^2 ∧ v ≤ k^2*a ∧
      f (i+a) = f i+a*gap f i+6*u ∧ gap f (i+a) = gap f i+6*v := by
  induction a with
  | zero => exact ⟨0,0,by simp⟩
  | succ a ih =>
    obtain ⟨u,v,hu,hv,he,ht⟩ := ih (by omega)
    obtain ⟨_,_,_,h1,h2,r,hr,_,h3⟩ := hf (i+a) (by omega)
    have hr' := (mem_Icc.mp hr).2
    refine ⟨u+v,v+r,?_,?_,?_,?_⟩
    · nlinarith [Nat.zero_le (k^2*a)]
    · nlinarith
    · rw [add_mul,one_mul,← add_assoc i a 1]
      unfold gap at *
      omega
    · have e : f (i+a+2) - f (i+a+1) = f (i+a+1)-f (i+a) + 6*r := by omega
      rw [← add_assoc i a 1]
      change f (i+a+2) - f (i+a+1) = _
      rw [e, show f (i+a+1)-f (i+a) = _ from ht]
      ring

def anchor (f : Seq) (i : ℕ) := f (i+1) + gap f i
def window (k N n t : ℕ) := (Icc t (t+6*k^2)).filter (node N n)
def kids (k N n x y : ℕ) := (range (N/2)).filter (edge k N n x y)
theorem choices (x y : ℕ) :
    kids k N n x y ⊆ window k N n (y+(y-x)) := by
  intro z hz
  obtain ⟨_,_,hn,h1,h2,r,hr,_,e⟩ := (mem_filter.mp hz).2
  have := (mem_Icc.mp hr).2
  exact mem_filter.mpr ⟨mem_Icc.mpr (by omega),hn⟩

theorem tube (hf : chain k N n i f) (hl : f i < f (i+1))
    (hi : i+2 ≤ k) :
    ∃ e ≤ 6*k^4, anchor f i = f 0+(i+2)*gap f 0+e := by
  obtain ⟨u,v,hu,hv,he,ht⟩ := motion (a:=i) (i:=0) hf (by omega)
  rw [zero_add] at he ht
  refine ⟨6*u+12*v,?_,?_⟩
  · have hq : i^2 + 2*i ≤ k^2 := by nlinarith
    nlinarith only [hu,hv,Nat.mul_le_mul_left (k^2) hq]
  · have hh : f (i+1) = f i + gap f i := by unfold gap; omega
    unfold anchor
    rw [hh,he,ht]
    ring

def rich (k N n Y M : ℕ) := (range (Y+1)).filter fun t => M ≤ (window k N n t).card
def event (k N n Y M : ℕ) (p : Pair) :=
  ∃ (i : ℕ) (f : Seq), i+2 ≤ k ∧ f 0 = p.1 ∧ gap f 0 = p.2 ∧
    chain k N n i f ∧ f i < f (i+1) ∧ anchor f i ≤ Y ∧
    M ≤ (kids k N n (f i) (f (i+1))).card

variable (A V R : Finset ℕ)
def hit (i e : ℕ) := (A ×ˢ V).filter fun p => p.1+(i+2)*p.2+e ∈ R

theorem mult (i e : ℕ) : (hit A V R i e).card ≤ R.card*min A.card V.card := by
  rw [show R.card*min A.card V.card = min (R.card*A.card) (R.card*V.card) by
    rcases le_total A.card V.card with h|h
    · rw [min_eq_left h,min_eq_left (Nat.mul_le_mul_left _ h)]
    · rw [min_eq_right h,min_eq_right (Nat.mul_le_mul_left _ h)]]
  apply le_min
  · rw [← card_product]
    apply card_le_card_of_injOn (fun p => (p.1+(i+2)*p.2+e,p.1))
    · intro p h
      obtain ⟨hm,hp⟩ := mem_filter.mp h
      exact mem_product.mpr ⟨hp,(mem_product.mp hm).1⟩
    · rintro ⟨x,v⟩ _ ⟨y,w⟩ _ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h,rfl⟩ := h
      exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (by omega : 0 < i+2)
        (Nat.add_left_cancel (Nat.add_right_cancel h)))
  · rw [← card_product]
    apply card_le_card_of_injOn (fun p => (p.1+(i+2)*p.2+e,p.2))
    · intro p h
      obtain ⟨hm,hp⟩ := mem_filter.mp h
      exact mem_product.mpr ⟨hp,(mem_product.mp hm).2⟩
    · rintro ⟨x,v⟩ _ ⟨y,w⟩ _ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h,rfl⟩ := h
      exact Prod.ext (show x=y by omega) rfl

theorem spread (k N n Y M : ℕ) :
    ((A ×ˢ V).filter (event k N n Y M)).card ≤
      k*((6*k^4+1)*((rich k N n Y M).card*min A.card V.card)) := by
  let R₀ := rich k N n Y M
  let U := fun i => (range (6*k^4+1)).biUnion (hit A V R₀ i)
  have sub : (A ×ˢ V).filter (event k N n Y M) ⊆ (range k).biUnion U := by
    intro p hp
    obtain ⟨hm,i,g,hi,hx,hv,hg,hl,hy,hc⟩ := mem_filter.mp hp
    obtain ⟨e,he,ha⟩ := tube hg hl hi
    rw [hx,hv] at ha
    refine mem_biUnion.mpr ⟨i,mem_range.mpr (by omega),mem_biUnion.mpr
      ⟨e,mem_range.mpr (by omega),mem_filter.mpr ⟨hm,?_⟩⟩⟩
    rw [← ha]
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),hc.trans (card_le_card (choices _ _))⟩
  have h (i : ℕ) : (U i).card ≤ (6*k^4+1)*(R₀.card*min A.card V.card) := by
    apply card_biUnion_le.trans
    simpa using sum_le_sum (s:=range (6*k^4+1)) (fun e _ => mult A V R₀ i e)
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  simpa using sum_le_sum (s:=range k) (fun i _ => h i)
def slots (k N n t : ℕ) := (range (6*k^2+1)).filter fun h => node N n (t+h)

theorem slot_count (t : ℕ) : (slots k N n t).card = (window k N n t).card := by
  apply card_bij (fun h _ => t+h)
  · intro h hh
    obtain ⟨e,he⟩ := mem_filter.mp hh
    rw [mem_range] at e
    exact mem_filter.mpr ⟨mem_Icc.mpr (by omega),he⟩
  · intro a _ b _ he
    omega
  · intro y hy
    obtain ⟨e,he⟩ := mem_filter.mp hy
    rw [mem_Icc] at e
    exact ⟨y-t,mem_filter.mpr ⟨mem_range.mpr (by omega),by rwa [Nat.add_sub_of_le e.1]⟩,
      Nat.add_sub_of_le e.1⟩

def shifts (k N n Y s : ℕ) :=
  ∑ h ∈ powersetCard s (range (6*k^2+1)),
    ((range (Y+1)).filter fun t => ∀ a ∈ h, node N n (t+a)).card

theorem incidence (k N n Y s : ℕ) :
    ∑ t ∈ range (Y+1), Nat.choose (window k N n t).card s = shifts k N n Y s := by
  unfold shifts
  let R := powersetCard s (range (6*k^2+1))
  have aux (t : ℕ) :
      Nat.choose (window k N n t).card s =
        ∑ h ∈ R, if (∀ a ∈ h, node N n (t+a)) then 1 else 0 := by
    have he : R.filter (fun h => ∀ a ∈ h, node N n (t+a)) =
        powersetCard s (slots k N n t) := by
      ext h
      rw [mem_filter,mem_powersetCard,mem_powersetCard]
      constructor
      · rintro ⟨⟨hs,hc⟩,hx⟩
        exact ⟨fun a ha => mem_filter.mpr ⟨hs ha,hx a ha⟩,hc⟩
      · rintro ⟨hs,hc⟩
        exact ⟨⟨fun _ ha => (mem_filter.mp (hs ha)).1,hc⟩,
          fun _ ha => (mem_filter.mp (hs ha)).2⟩
    rw [← sum_filter,he,sum_const,nsmul_eq_mul,mul_one,card_powersetCard,slot_count]
    rfl
  simp_rw [aux]
  rw [sum_comm]
  apply sum_congr rfl
  intro h _
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rfl

theorem adaptive_bound (k N n Y M s : ℕ) :
    ((A ×ˢ V).filter (event k N n Y M)).card * Nat.choose M s ≤
      k * ((6*k^4+1)*(shifts k N n Y s * min A.card V.card)) := by
  have h : (rich k N n Y M).card * Nat.choose M s ≤ shifts k N n Y s := by
    rw [← incidence]
    calc
      _ = ∑ _t ∈ rich k N n Y M, Nat.choose M s := by simp
      _ ≤ ∑ t ∈ rich k N n Y M, Nat.choose (window k N n t).card s :=
        sum_le_sum fun t ht => Nat.choose_le_choose _ (mem_filter.mp ht).2
      _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
  refine (Nat.mul_le_mul_right _ (spread A V k N n Y M)).trans ?_
  calc
    _ = k * ((6*k^4+1)*((rich k N n Y M).card * Nat.choose M s * min A.card V.card)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h))
/- Count only offsets arising from actual prime curvatures. -/
def offsets (k : ℕ) := ((Icc 2 (k^2)).filter Nat.Prime).image (fun r => 6*r)
def primeSlots (k N n t : ℕ) := (offsets k).filter fun h => node N n (t+h)
def primeRich (k N n Y M : ℕ) :=
  (range (Y+1)).filter fun t => M ≤ (primeSlots k N n t).card

theorem prime_choices (x y : ℕ) :
    (kids k N n x y).card ≤ (primeSlots k N n (y+(y-x))).card := by
  apply card_le_card_of_injOn (fun z => z-(y+(y-x)))
  · intro z hz
    obtain ⟨_,_,hn,h1,_,r,hr,hp,e⟩ := (mem_filter.mp hz).2
    exact mem_filter.mpr ⟨mem_image.mpr ⟨r,mem_filter.mpr ⟨hr,hp⟩,by dsimp; omega⟩,
      by rwa [Nat.add_sub_of_le (by omega : y+(y-x) ≤ z)]⟩
  · intro a ha b hb h
    dsimp at h
    have ea := (mem_Icc.mp (mem_filter.mp (choices x y ha)).1).1
    have eb := (mem_Icc.mp (mem_filter.mp (choices x y hb)).1).1
    omega

theorem prime_spread (k N n Y M : ℕ) :
    ((A ×ˢ V).filter (event k N n Y M)).card ≤
      k*((6*k^4+1)*((primeRich k N n Y M).card*min A.card V.card)) := by
  let R₀ := primeRich k N n Y M
  let U := fun i => (range (6*k^4+1)).biUnion (hit A V R₀ i)
  have sub : (A ×ˢ V).filter (event k N n Y M) ⊆ (range k).biUnion U := by
    intro p hp
    obtain ⟨hm,i,g,hi,hx,hv,hg,hl,hy,hc⟩ := mem_filter.mp hp
    obtain ⟨e,he,ha⟩ := tube hg hl hi
    rw [hx,hv] at ha
    refine mem_biUnion.mpr ⟨i,mem_range.mpr (by omega),mem_biUnion.mpr
      ⟨e,mem_range.mpr (by omega),mem_filter.mpr ⟨hm,?_⟩⟩⟩
    rw [← ha]
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),hc.trans (prime_choices _ _)⟩
  have h (i : ℕ) : (U i).card ≤ (6*k^4+1)*(R₀.card*min A.card V.card) := by
    apply card_biUnion_le.trans
    simpa using sum_le_sum (s:=range (6*k^4+1)) (fun e _ => mult A V R₀ i e)
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  simpa using sum_le_sum (s:=range k) (fun i _ => h i)
def primeShifts (k N n Y s : ℕ) :=
  ∑ h ∈ powersetCard s (offsets k),
    ((range (Y+1)).filter fun t => ∀ a ∈ h, node N n (t+a)).card

theorem prime_incidence (k N n Y s : ℕ) :
    ∑ t ∈ range (Y+1), Nat.choose (primeSlots k N n t).card s = primeShifts k N n Y s := by
  unfold primeShifts
  let R := powersetCard s (offsets k)
  have aux (t : ℕ) :
      Nat.choose (primeSlots k N n t).card s =
        ∑ h ∈ R, if (∀ a ∈ h, node N n (t+a)) then 1 else 0 := by
    have he : R.filter (fun h => ∀ a ∈ h, node N n (t+a)) =
        powersetCard s (primeSlots k N n t) := by
      ext h
      rw [mem_filter,mem_powersetCard,mem_powersetCard]
      constructor
      · rintro ⟨⟨hs,hc⟩,hx⟩
        exact ⟨fun a ha => mem_filter.mpr ⟨hs ha,hx a ha⟩,hc⟩
      · rintro ⟨hs,hc⟩
        exact ⟨⟨fun _ ha => (mem_filter.mp (hs ha)).1,hc⟩,
          fun _ ha => (mem_filter.mp (hs ha)).2⟩
    rw [← sum_filter,he,sum_const,nsmul_eq_mul,mul_one,card_powersetCard]
    rfl
  simp_rw [aux]
  rw [sum_comm]
  apply sum_congr rfl
  intro h _
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rfl

theorem prime_adaptive_bound (k N n Y M s : ℕ) :
    ((A ×ˢ V).filter (event k N n Y M)).card * Nat.choose M s ≤
      k * ((6*k^4+1)*(primeShifts k N n Y s * min A.card V.card)) := by
  have h : (primeRich k N n Y M).card * Nat.choose M s ≤ primeShifts k N n Y s := by
    rw [← prime_incidence]
    calc
      _ = ∑ _t ∈ primeRich k N n Y M, Nat.choose M s := by simp
      _ ≤ ∑ t ∈ primeRich k N n Y M, Nat.choose (primeSlots k N n t).card s :=
        sum_le_sum fun t ht => Nat.choose_le_choose _ (mem_filter.mp ht).2
      _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
  refine (Nat.mul_le_mul_right _ (prime_spread A V k N n Y M)).trans ?_
  calc
    _ = k * ((6*k^4+1)*((primeRich k N n Y M).card * Nat.choose M s * min A.card V.card)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h))
#print axioms prime_choices
#print axioms prime_incidence
#print axioms prime_adaptive_bound
#print axioms tube
#print axioms incidence
#print axioms adaptive_bound
end
end CurvatureBulk


