import Mathlib
namespace CurvatureBlock
open Finset
open scoped Classical
noncomputable section
abbrev Seq := ℕ → ℕ
abbrev Pair := ℕ × ℕ
def node (N n x : ℕ) := 5 ≤ x ∧ x < N/2 ∧ Nat.Prime x ∧ Nat.Prime (n-x)
def bend (k x y z : ℕ) := ∃ r ∈ Finset.Icc 2 (k^2), Nat.Prime r ∧ x+z = 2*y+6*r
def edge (k N n x y z : ℕ) :=
  node N n x ∧ node N n y ∧ node N n z ∧ x < y ∧ y < z ∧ bend k x y z

variable {k N n a b d : ℕ} {f g : Seq}
def chain (k N n d : ℕ) (f : Seq) :=
  ∀ i < d, edge k N n (f i) (f (i+1)) (f (i+2))
def atPair (f : Seq) (a : ℕ) : Pair := (f a,f (a+1))
def left (a : ℕ) (f : Seq) : Seq := fun i => if i < a+2 then f i else 0
def right (a : ℕ) (f : Seq) : Seq := fun i => f (a+i)
def glue (a : ℕ) (f g : Seq) : Seq := fun i => if i < a then f i else g (i-a)

theorem glue_left (h : atPair f a = atPair g 0) {i : ℕ} (hi : i < a+2) :
    glue a f g i = f i := by
  have h1 : f a = g 0 := congrArg Prod.fst h
  have h2 : f (a+1) = g 1 := congrArg Prod.snd h
  by_cases he : i < a
  · simp [glue,he]
  rcases (show i = a ∨ i = a+1 by omega) with e|e
  · simp [glue,e,h1]
  · simp [glue,e,h2]

theorem glue_right (a : ℕ) (f g : Seq) (i : ℕ) : glue a f g (a+i) = g i := by
  simp [glue]

theorem join (hf : chain k N n a f) (hg : chain k N n b g)
    (h : atPair f a = atPair g 0) : chain k N n (a+b) (glue a f g) := by
  intro i hi
  by_cases ha : i < a
  · rw [glue_left h (by omega : i < a+2),glue_left h (by omega : i+1<a+2),
        glue_left h (by omega : i+2<a+2)]
    exact hf i ha
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt ha)
  rw [add_assoc a j 1,add_assoc a j 2,glue_right,glue_right,glue_right]
  exact hg j (by omega)

def pad (d N : ℕ) (u : Fin (d+2) → Fin (N/2)) : Seq :=
  fun i => if hi : i < d+2 then (u ⟨i,hi⟩).val else 0

def walks (k N n d : ℕ) : Finset Seq :=
  (univ.image (pad d N)).filter (chain k N n d)

theorem mem_walks (hd : 0 < d) :
    f ∈ walks k N n d ↔ chain k N n d f ∧ ∀ i, d+2 ≤ i → f i = 0 := by
  constructor
  · intro hf
    obtain ⟨h,hf⟩ := mem_filter.mp hf
    obtain ⟨u,_,rfl⟩ := mem_image.mp h
    exact ⟨hf,fun i hi => by simp [pad,not_lt.mpr hi]⟩
  · rintro ⟨hf,hz⟩
    have lim (i : Fin (d+2)) : f i < N/2 := by
      by_cases h : i.val < d
      · exact (hf _ h).1.2.1
      · have hi := i.isLt
        by_cases ht : i.val = 1
        · rw [ht]; exact (hf 0 hd).2.1.2.1
        have hi' := (hf (i.val-2) (by omega)).2.2.1.2.1
        rwa [Nat.sub_add_cancel (by omega : 2 ≤ i.val)] at hi'
    refine mem_filter.mpr ⟨mem_image.mpr ⟨fun i => ⟨f i,lim i⟩,mem_univ _,?_⟩,hf⟩
    funext i
    by_cases hi : i < d+2
    · simp [pad,hi]
    · simp [pad,hi,hz i (by omega)]

def incoming (k N n a : ℕ) (s : Pair) := (walks k N n a).filter fun f => atPair f a = s
def outgoing (k N n b : ℕ) (s : Pair) := (walks k N n b).filter fun g => atPair g 0 = s
def through (k N n a b : ℕ) (s : Pair) :=
  (walks k N n (a+b)).filter fun f => atPair f a = s

theorem split {s : Pair} (ha : 0 < a) (hb : 0 < b)
    (hf : f ∈ through k N n a b s) :
    left a f ∈ incoming k N n a s ∧ right a f ∈ outgoing k N n b s ∧
    glue a (left a f) (right a f) = f := by
  obtain ⟨hf,he⟩ := mem_filter.mp hf
  obtain ⟨hc,hz⟩ := (mem_walks (by omega : 0 < a+b)).mp hf
  refine ⟨mem_filter.mpr ⟨(mem_walks ha).mpr ⟨?_,?_⟩,?_⟩,
    mem_filter.mpr ⟨(mem_walks hb).mpr ⟨?_,?_⟩,?_⟩,?_⟩
  · intro i hi
    simp only [left,ite_eq_left (by omega : i < a+2),ite_eq_left (by omega : i+1<a+2),
      ite_eq_left (by omega : i+2<a+2)]
    exact hc i (by omega)
  · exact fun i hi => by simp [left, not_lt.mpr hi]
  · simpa [atPair,left] using he
  · intro i hi
    simpa only [right,add_assoc] using hc (a+i) (by omega)
  · exact fun i hi => hz _ (by omega)
  · simpa [atPair,right] using he
  · funext i
    by_cases hi : i < a
    · simp [glue,hi,left,show i<a+2 by omega]
    · simp [glue,hi,right,Nat.add_sub_of_le (by omega : a ≤ i)]
theorem bij_parts {s : Pair} (ha : 0 < a) (hb : 0 < b)
    (hf : f ∈ incoming k N n a s) (hg : g ∈ outgoing k N n b s) :
    glue a f g ∈ through k N n a b s ∧ left a (glue a f g) = f ∧
      right a (glue a f g) = g := by
  obtain ⟨hf,he⟩ := mem_filter.mp hf
  obtain ⟨hg,ht⟩ := mem_filter.mp hg
  obtain ⟨hc,hz⟩ := (mem_walks ha).mp hf
  obtain ⟨hd,hw⟩ := (mem_walks hb).mp hg
  have hm := he.trans ht.symm
  refine ⟨mem_filter.mpr ⟨(mem_walks (by omega : 0<a+b)).mpr ⟨join hc hd hm,?_⟩,?_⟩,?_,?_⟩
  · intro i hi
    simp only [glue,ite_eq_right (by omega : ¬ i<a)]
    exact hw _ (by omega)
  · unfold atPair
    rw [glue_left hm (by omega : a<a+2),glue_left hm (by omega : a+1<a+2)]
    exact he
  · funext i
    by_cases h : i<a+2
    · simp [left,h,glue_left hm h]
    · simp [left,h,hz i (by omega)]
  · exact funext (glue_right a f g)

theorem product (ha : 0<a) (hb : 0<b) (s : Pair) :
    (through k N n a b s).card =
    (incoming k N n a s).card * (outgoing k N n b s).card := by
  rw [← card_product]
  apply card_bij (fun f _ => (left a f,right a f))
  · intro f hf
    have h := split ha hb hf
    exact mem_product.mpr ⟨h.1,h.2.1⟩
  · intro f hf g hg h
    obtain ⟨h1,h2⟩ := Prod.mk.inj h
    have he := (split ha hb hf).2.2
    rw [h1,h2,(split ha hb hg).2.2] at he
    exact he.symm
  · rintro ⟨f,g⟩ h
    obtain ⟨hf,hg⟩ := mem_product.mp h
    obtain ⟨hm,hl,hr⟩ := bij_parts ha hb hf hg
    exact ⟨_,hm,Prod.ext hl hr⟩

def bounds (k N n a b : ℕ) := (walks k N n (a+b)).image (fun f => atPair f a)

theorem count (k N n : ℕ) (ha : 0<a) (hb : 0<b) :
    (walks k N n (a+b)).card =
    ∑ s ∈ bounds k N n a b, (incoming k N n a s).card * (outgoing k N n b s).card := by
  simp only [← product ha hb]
  exact card_eq_sum_card_fiberwise (f := fun f => atPair f a)
    (fun _ h => mem_image_of_mem _ h)

def fork (k N n d : ℕ) (f : Seq) :=
  ∃ i < d, (∃ z, edge k N n (f i) (f (i+1)) z ∧ z ≠ f (i+2)) ∨
    (∃ x, edge k N n x (f (i+1)) (f (i+2)) ∧ x ≠ f i)

theorem forced (hg : chain k N n d g) (hf : ¬ fork k N n d f)
    (hs : atPair f a = atPair g a) (ha : a ≤ d) :
    ∀ i ≤ d, atPair f i = atPair g i := by
  have pre (i : ℕ) (hi : i < d) (e : atPair f (i+1) = atPair g (i+1)) :
      atPair f i = atPair g i := by
    obtain ⟨h1,h2⟩ := Prod.mk.inj e
    have hh := hg i hi
    rw [← h1,← h2] at hh
    refine Prod.ext ?_ h1
    exact (not_not.mp fun h => hf ⟨i,hi,Or.inr ⟨_,hh,h⟩⟩).symm
  have post (i : ℕ) (hi : i < d) (e : atPair f i = atPair g i) :
      atPair f (i+1) = atPair g (i+1) := by
    obtain ⟨h1,h2⟩ := Prod.mk.inj e
    have hh := hg i hi
    rw [← h1,← h2] at hh
    refine Prod.ext h2 ?_
    exact (not_not.mp fun h => hf ⟨i,hi,Or.inl ⟨_,hh,h⟩⟩).symm
  intro i hi
  by_cases h : i ≤ a
  · induction a, h using Nat.le_induction with
    | base => exact hs
    | succ j h ih => exact ih (pre j (by omega) hs) (by omega)
  · have h' : a ≤ i := by omega
    clear h
    induction i, h' using Nat.le_induction with
    | base => exact hs
    | succ j _ ih => exact post j (by omega) (ih (by omega))

theorem unique {s : Pair} (ha : 0<a) (hb : 0<b) (hf : f ∈ through k N n a b s)
    (hu : ¬ fork k N n (a+b) f) :
    (incoming k N n a s).card * (outgoing k N n b s).card = 1 := by
  rw [← product ha hb]
  apply card_eq_one.mpr
  refine ⟨f,eq_singleton_iff_unique_mem.mpr ⟨hf,?_⟩⟩
  intro g hg
  obtain ⟨hf,hf'⟩ := mem_filter.mp hf
  obtain ⟨hg,hg'⟩ := mem_filter.mp hg
  have hd : 0<a+b := by omega
  obtain ⟨hc,hz⟩ := (mem_walks hd).mp hg
  have e := forced hc hu (hf'.trans hg'.symm) (by omega)
  funext i
  by_cases hi : i ≤ a+b
  · exact (congrArg Prod.fst (e i hi)).symm
  by_cases hl : i = a+b+1
  · rw [hl]
    exact (congrArg Prod.snd (e (a+b) le_rfl)).symm
  · rw [hz i (by omega),((mem_walks hd).mp hf).2 i (by omega)]
theorem shifted (hc : chain k N n d f) (h : fork k N n d f) :
    ∃ i < d, ∃ r ∈ Icc 2 (k^2), Nat.Prime r ∧
    f i + f (i+2) = 2*f (i+1)+6*r ∧
    ∃ t ∈ Icc 2 (k^2), Nat.Prime t ∧ t ≠ r ∧
    ∃ j ∈ ({i,i+2} : Finset ℕ), ∃ u : ℕ, node N n u ∧ u+6*r = f j+6*t := by
  obtain ⟨i,hi,hs⟩ := h
  obtain ⟨r,hr,hpr,he⟩ := (hc i hi).2.2.2.2.2
  refine ⟨i,hi,r,hr,hpr,he,?_⟩
  rcases hs with ⟨u,hf,hu⟩ | ⟨u,hf,hu⟩
  · obtain ⟨t,ht,hpt,het⟩ := hf.2.2.2.2.2
    exact ⟨t,ht,hpt,by omega,i+2,by simp,u,hf.2.2.1,by omega⟩
  · obtain ⟨t,ht,hpt,het⟩ := hf.2.2.2.2.2
    exact ⟨t,ht,hpt,by omega,i,by simp,u,hf.1,by omega⟩

theorem overlap_iff {s : Pair} (ha : 0<a) (hb : 0<b) :
    s ∈ bounds k N n a b ↔
    (incoming k N n a s).Nonempty ∧ (outgoing k N n b s).Nonempty := by
  constructor
  · intro h
    obtain ⟨f,hf,he⟩ := mem_image.mp h
    have H : f ∈ through k N n a b s := mem_filter.mpr ⟨hf,he⟩
    exact ⟨⟨_,(split ha hb H).1⟩,⟨_,(split ha hb H).2.1⟩⟩
  · rintro ⟨⟨f,hf⟩,⟨g,hg⟩⟩
    obtain ⟨hm,he⟩ := mem_filter.mp (bij_parts ha hb hf hg).1
    exact mem_image.mpr ⟨_,hm,he⟩

def uniqueBounds (k N n a b : ℕ) := (bounds k N n a b).filter fun s =>
  (incoming k N n a s).card * (outgoing k N n b s).card = 1

theorem loss (k N n : ℕ) (ha : 0<a) (hb : 0<b) :
    (walks k N n (a+b)).card ≤ (uniqueBounds k N n a b).card +
      ((walks k N n (a+b)).filter (fork k N n (a+b))).card := by
  let A := walks k N n (a+b)
  let bad := fork k N n (a+b)
  have aux {f : Seq} (hf : f ∈ A.filter fun x => ¬ bad x) :
      atPair f a ∈ uniqueBounds k N n a b := by
    obtain ⟨hm,he⟩ := mem_filter.mp hf
    exact mem_filter.mpr ⟨mem_image_of_mem (fun g => atPair g a) hm,
      unique ha hb (mem_filter.mpr ⟨hm,rfl⟩) he⟩
  have h : (A.filter fun x => ¬ bad x).card ≤ (uniqueBounds k N n a b).card := by
    apply card_le_card_of_injOn (fun f => atPair f a)
    · exact fun _ hf => aux hf
    intro f hf g hg e
    have hc := (mem_filter.mp (aux hf)).2
    rw [← product ha hb] at hc
    obtain ⟨w,hw⟩ := card_eq_one.mp hc
    have he : f ∈ through k N n a b (atPair f a) := mem_filter.mpr ⟨(mem_filter.mp hf).1,rfl⟩
    have hi : g ∈ through k N n a b (atPair f a) := mem_filter.mpr ⟨(mem_filter.mp hg).1,e.symm⟩
    rw [hw,mem_singleton] at he hi
    exact he.trans hi.symm
  have hj := card_filter_add_card_filter_not (s := A) bad
  change A.card ≤ (uniqueBounds k N n a b).card + (A.filter bad).card
  omega

#print axioms join
#print axioms count
#print axioms unique
#print axioms shifted
#print axioms overlap_iff
#print axioms loss
end
end CurvatureBlock
namespace CurvatureBlock
open Finset
open scoped Classical
noncomputable section

theorem inflation {s r k : ℕ} (H : ℕ → ℚ) (hH : ∀ i, 0 ≤ H i)
    (hs : k ≤ 4*r*2^s) (hend : 1 ≤ (4:ℚ)^k * H s) {B : ℚ} (hb : 1 ≤ B)
    (hsmall : (4:ℚ)^(4*r) * (B * H 0) < 1) :
    ∃ i < s, B * (H i)^2 < H (i+1) := by
  by_contra! h
  have hb0 : 0 ≤ B := by linarith
  have growth (i : ℕ) (hi : i ≤ s) : B * H i ≤ (B * H 0)^(2^i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ 2 i,pow_mul]
      refine le_trans ?_ (pow_le_pow_left₀ (mul_nonneg hb0 (hH i)) (ih (by omega)) 2)
      nlinarith only [mul_le_mul_of_nonneg_left (h i hi) hb0]
  have p : ((4:ℚ)^(4*r)*(B*H 0))^(2^s) < 1 :=
    pow_lt_one₀ (mul_nonneg (by positivity) (mul_nonneg hb0 (hH 0))) hsmall (by positivity)
  rw [mul_pow,← pow_mul] at p
  have hc : 1 ≤ (4:ℚ)^(4*r*2^s) * ((B*H 0)^(2^s)) := by
    apply hend.trans
    refine mul_le_mul (pow_le_pow_right₀ (by norm_num) hs) ?_ (hH s) (by positivity)
    exact (le_mul_of_one_le_left (hH s) hb).trans (growth s le_rfl)
  exact (not_lt.mpr hc) p

def starts (N n : ℕ) : Finset Pair :=
  ((range (N/2)) ×ˢ (range (N/2))).filter fun s =>
    node N n s.1 ∧ node N n s.2 ∧ s.1 < s.2

def scale (k N n d : ℕ) : ℚ :=
  ((d:ℚ)+1) * (walks k N n d).card / (starts N n).card

theorem initial_segment {k N n d l : ℕ} {f : Seq} (hf : chain k N n l f) (hd : 0<d) (hl : d ≤ l) :
    (walks k N n d).Nonempty := by
  refine ⟨left d f,(mem_walks hd).mpr ⟨?_,?_⟩⟩
  · intro i hi
    simp only [left,ite_eq_left (by omega : i < d+2),ite_eq_left (by omega : i+1<d+2),
      ite_eq_left (by omega : i+2<d+2)]
    exact hf i (by omega)
  · intro i hi
    simp [left,not_lt.mpr hi]

theorem needed {k n r s : ℕ} {f : Seq} (hf : chain k (2^k) n (k-2) f) (hr : 0<r)
    (ht : r*2^s ≤ k-2) (hs : k ≤ 4*r*2^s) {B : ℚ} (hb : 1 ≤ B)
    (hsmall : (4:ℚ)^(4*r) * (B * scale k (2^k) n r) < 1) :
    ∃ i < s, B * (scale k (2^k) n (r*2^i))^2 <
      scale k (2^k) n (r*2^(i+1)) := by
  have hd : 0 < r*2^s := by positivity
  have hp : (starts (2^k) n).Nonempty := by
    obtain ⟨hx,hy,_,hlt,_,_⟩ := hf 0 (by omega)
    exact ⟨(f 0,f 1),mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr hx.2.1,
      mem_range.mpr hy.2.1⟩,hx,hy,hlt⟩⟩
  have hcard : (starts (2^k) n).card ≤ 4^k := by
    unfold starts
    refine (card_filter_le _ _).trans ?_
    rw [card_product,card_range,show 4^k=(2:ℕ)^k*2^k by rw [← mul_pow]; norm_num]
    exact Nat.mul_le_mul (Nat.div_le_self _ _) (Nat.div_le_self _ _)
  apply inflation (s:=s) (k:=k) (r:=r) (fun i => scale k (2^k) n (r*2^i))
    (fun i => by unfold scale; positivity) hs _ hb (by simpa using hsmall)
  unfold scale
  rw [← mul_div_assoc,le_div_iff₀ (by exact_mod_cast card_pos.mpr hp),one_mul]
  have h1 : (1:ℚ) ≤ (walks k (2^k) n (r*2^s)).card := by
    exact_mod_cast card_pos.mpr (initial_segment hf hd ht)
  have h2 : (1:ℚ) ≤ ((r*2^s : ℕ):ℚ)+1 := by simp
  exact le_trans (by exact_mod_cast hcard : ((starts (2^k) n).card : ℚ) ≤ 4^k)
    (le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le h2 h1))
#print axioms needed
end
end CurvatureBlock

