import Mathlib
namespace CurvatureSame
open Finset
open scoped Classical
noncomputable section
variable {α β γ ι : Type*} [DecidableEq β] [DecidableEq γ]
def fibre (S : Finset α) (x : α → β) (b : β) := S.filter fun a => x a = b

theorem count_by (S : Finset α) (x : α → β) {T : Finset β} (h : ∀ a ∈ S, x a ∈ T) :
    S.card = ∑ b ∈ T, (fibre S x b).card :=
  card_eq_sum_card_fiberwise (f := x) (fun _ ha => h _ ha)

def light (S : Finset α) (x : α → β) (m : α → γ) (C : ℕ) :=
  S.filter fun a =>
    let F := fibre S x (x a)
    C * (F.image m).card * (fibre F m (m a)).card < F.card

theorem one_cut (S : Finset α) (x : α → β) (m : α → γ) (C : ℕ) :
    C * (light S x m C).card ≤ S.card := by
  have h (b : β) (hb : b ∈ S.image x) :
      C * (fibre (light S x m C) x b).card ≤ (fibre S x b).card := by
    let F := fibre S x b
    let A := fibre (light S x m C) x b
    have sub : A ⊆ F := fun a ha => by
      obtain ⟨ha,he⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨(mem_filter.mp ha).1,he⟩
    have aux (v : γ) (hv : v ∈ F.image m) :
        C * (F.image m).card * (fibre A m v).card ≤ F.card := by
      by_cases e : (fibre A m v).Nonempty
      · obtain ⟨a,ha⟩ := e
        obtain ⟨ha,hm⟩ := mem_filter.mp ha
        obtain ⟨ha,hx⟩ := mem_filter.mp ha
        have h1 := (mem_filter.mp ha).2
        dsimp only at h1
        rw [hx,hm] at h1
        exact (Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter _ sub))).trans h1.le
      · simp [not_nonempty_iff_eq_empty.mp e]
    obtain ⟨a,ha,he⟩ := mem_image.mp hb
    have hp : 0 < (F.image m).card := card_pos.mpr
      ⟨_,mem_image_of_mem m (show a ∈ F from mem_filter.mpr ⟨ha,he⟩)⟩
    have e := sum_le_sum aux
    rw [← mul_sum, ← count_by A m (T := F.image m) (fun _ ha => mem_image_of_mem m (sub ha)),
      sum_const,nsmul_eq_mul,mul_comm C,mul_assoc] at e
    exact le_of_mul_le_mul_left e hp
  have e := sum_le_sum h
  rw [← mul_sum, ← count_by (light S x m C) x (T := S.image x)
    (fun _ ha => mem_image_of_mem x (mem_filter.mp ha).1),
    ← count_by S x (T := S.image x) (fun _ ha => mem_image_of_mem x ha)] at e
  exact e

theorem simultaneous (S : Finset α) (I : Finset ι) (x : ι → α → β) (m : ι → α → γ)
    (hs : S.Nonempty) :
    ∃ a ∈ S, ∀ i ∈ I, let F := fibre S (x i) (x i a)
      F.card ≤ (I.card+1)*(F.image (m i)).card * (fibre F (m i) (m i a)).card := by
  let B := fun i => light S (x i) (m i) (I.card+1)
  have e : (I.card+1)*(I.biUnion B).card ≤ I.card * S.card := by
    refine (Nat.mul_le_mul_left _ card_biUnion_le).trans ?_
    rw [mul_sum]
    simpa using (sum_le_sum (s := I) fun i _ => one_cut S (x i) (m i) (I.card+1))
  have ht : (I.biUnion B).card < S.card := by
    by_contra! h
    have hh := Nat.mul_le_mul_left (I.card+1) h
    have := card_pos.mpr hs
    nlinarith
  obtain ⟨a,ha,hb⟩ := exists_mem_notMem_of_card_lt_card ht
  refine ⟨a,ha,fun i hi => ?_⟩
  exact le_of_not_gt fun h => hb (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨ha,h⟩⟩)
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

def box (k a : ℕ) (p : Pair) : Finset Pair :=
  ((range (k^2*a^2+1)) ×ˢ (range (k^2*a+1))).image fun z =>
    let X := p.1+a*(p.2-p.1)+6*z.1
    (X,X+(p.2-p.1)+6*z.2)

theorem in_box (hf : chain k N n d f) (ha : 0<a) (h : i+a ≤ d) :
    pair f (i+a) ∈ box k a (pair f i) := by
  obtain ⟨u,v,hu,hv,he,ht⟩ := motion hf h
  refine mem_image.mpr ⟨(u,v),mem_product.mpr ⟨mem_range.mpr (by omega),
    mem_range.mpr (by omega)⟩,?_⟩
  have h1 := (hf (i+a-1) (by omega)).2.2.2.2.1
  rw [show i+a-1+2 = i+a+1 by omega, Nat.sub_add_cancel (by omega : 1 ≤ i+a)] at h1
  unfold pair
  simp only
  unfold gap at he ht
  congr 1 <;> omega

abbrev Cut := ℕ × ℕ × ℕ
def ends (c : Cut) (f : Seq) := (pair f c.1,pair f (c.1+c.2.1+c.2.2))
def mid (c : Cut) (f : Seq) := pair f (c.1+c.2.1)

theorem same_path (S : Finset Seq) (I : Finset Cut)
    (ht : ∀ c ∈ I, 0<c.2.1 ∧ c.1+c.2.1+c.2.2 ≤ d)
    (hs : S.Nonempty) (hc : ∀ f ∈ S, chain k N n d f) :
    ∃ f ∈ S, ∀ c ∈ I, let F := fibre S (ends c) (ends c f)
      F.card ≤ (I.card+1)*((k^2*c.2.1^2+1)*(k^2*c.2.1+1))*
        (fibre F (mid c) (mid c f)).card := by
  obtain ⟨f,hf,hu⟩ := simultaneous S I ends mid hs
  refine ⟨f,hf,fun c h => ?_⟩
  obtain ⟨ha,hd⟩ := ht c h
  let F := fibre S (ends c) (ends c f)
  have sub : F.image (mid c) ⊆ box k c.2.1 (pair f c.1) := by
    intro p hp
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hp
    obtain ⟨hg,e⟩ := mem_filter.mp hg
    have hx : pair g c.1 = pair f c.1 := congrArg Prod.fst e
    rw [← hx]
    exact in_box (hc g hg) ha (by omega)
  have hi := (card_le_card sub).trans (show (box k c.2.1 (pair f c.1)).card ≤
      (k^2*c.2.1^2+1)*(k^2*c.2.1+1) by
    unfold box
    refine card_image_le.trans ?_
    simp [card_product])
  exact (hu c h).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hi))

#print axioms simultaneous
#print axioms motion
#print axioms same_path
end
end CurvatureSame
