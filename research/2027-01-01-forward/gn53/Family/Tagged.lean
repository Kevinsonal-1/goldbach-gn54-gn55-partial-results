import Moment
namespace GN53.Slots.Variance
open Finset
set_option maxHeartbeats 1800000

lemma positive_support {α : Type} [DecidableEq α] (A B : Finset α) (g : α → ℤ)
    (h₁ : ∀ t ∈ B, 0 ≤ g t) (h₂ : ∀ t ∈ A, t ∉ B → g t ≤ 0) :
    ∑ t ∈ A, g t ≤ ∑ t ∈ B, g t := by
  have h : ∑ t ∈ A \ B, g t ≤ 0 :=
    sum_nonpos fun t ht => h₂ _ (mem_sdiff.mp ht).1 (mem_sdiff.mp ht).2
  have h' : ∑ t ∈ A ∩ B, g t ≤ ∑ t ∈ B, g t :=
    sum_le_sum_of_subset_of_nonneg inter_subset_right (fun t ht _ => h₁ t ht)
  have he : A \ (A ∩ B) = A \ B := by ext t; simp
  rw [← sum_sdiff (show A ∩ B ⊆ A from inter_subset_left) (f:=g),he]
  omega

def offset {α : Type} (u : α → ℤ) (m : ℕ) (v : α × ℕ) : ℤ :=
  2*u v.1 + v.2 - m

lemma energy {α : Type} [Fintype α] (u : α → ℤ) (m : ℕ) :
    3*(∑ v ∈ (univ : Finset α) ×ˢ range (2*m), (2*offset u m v+1)^2) =
      2*(m:ℤ)*(48*(∑ t, (u t)^2) + Fintype.card α*(4*(m:ℤ)^2-1)) := by
  rw [sum_product,mul_sum]
  have he (t : α) : 3*(∑ i ∈ range (2*m), (2*offset u m (t,i)+1)^2) =
      2*(m:ℤ)*(48*(u t)^2+(4*(m:ℤ)^2-1)) := by
    have hh := shift_squares (2*m) (4*u t)
    push_cast at hh
    have hh' (i : ℕ) : 2*offset u m (t,i)+1 = 4*u t+2*i+1-2*m := by
      unfold offset
      ring
    simp_rw [hh']
    rw [hh]
    ring
  simp_rw [he]
  rw [← mul_sum,sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul]

theorem tagged {d k q : ℕ} (hq : 0 < q) (hk : 0 < k)
    (tag : W d → Fin q) (x : ℕ → ℤ)
    (hs : ∀ f g : W d, tag f = tag g → f ≠ g →
      (q:ℤ)*k ≤ |signed x f - signed x g|) :
    ((k:ℤ)*3^d)^2 ≤ ((q:ℤ)*k)^2 + 8*(∑ i ∈ range d, x i ^ 2) := by
  classical
  let D := q*k
  let R := k*3^d
  let A := (univ : Finset (W d)) ×ˢ range (2*D)
  let B := (univ : Finset (Fin q)) ×ˢ range (2*R)
  let phi : W d × ℕ → Fin q × ℤ := fun t => (tag t.1,offset (signed x) D t)
  let psi : Fin q × ℕ → Fin q × ℤ := fun t => (t.1,offset (fun _ => 0) R t)
  have ha : Set.InjOn phi (A : Set (W d × ℕ)) := by
    rintro ⟨f,i⟩ hi ⟨g,j⟩ hj he
    have hi' := mem_range.mp (mem_product.mp hi).2
    have hj' := mem_range.mp (mem_product.mp hj).2
    have ht : tag f = tag g := congrArg Prod.fst he
    have hy : 2*signed x f + (i:ℤ) - D = 2*signed x g + (j:ℤ) - D := congrArg Prod.snd he
    have hfg : f = g := by
      by_contra hn
      have h : (D:ℤ) ≤ |signed x f - signed x g| := by
        simpa only [D,Nat.cast_mul] using hs f g ht hn
      rw [abs_eq_max_neg] at h
      omega
    subst g
    simp only [Prod.mk.injEq]
    exact ⟨trivial,by omega⟩
  have hb : Set.InjOn psi (B : Set (Fin q × ℕ)) := by
    rintro ⟨f,i⟩ _ ⟨g,j⟩ _ he
    simp [psi,offset] at he
    exact Prod.ext he.1 he.2
  have hcard : A.card = B.card := by
    simp only [A,B,card_product,card_univ,card_range,Fintype.card_fun,Fintype.card_fin,D,R]
    ring
  let F : Fin q × ℤ → ℤ := fun t => (2*(R:ℤ))^2 - (2*t.2+1)^2
  have ht : ∑ t ∈ A.image phi, F t ≤ ∑ t ∈ B.image psi, F t := by
    apply positive_support
    · intro t ht
      obtain ⟨⟨f,i⟩,hi,rfl⟩ := mem_image.mp ht
      have hi' := mem_range.mp (mem_product.mp hi).2
      simp only [F,psi,offset,mul_zero,zero_add]
      apply sub_nonneg.mpr
      apply sq_le_sq.mpr
      simp only [abs_eq_max_neg]
      omega
    · rintro ⟨f,y⟩ _ hn
      have hn' : y < -(R:ℤ) ∨ (R:ℤ) ≤ y := by
        by_contra! hh
        apply hn
        refine mem_image.mpr ⟨(f,(y+R).toNat), mem_product.mpr
          ⟨mem_univ _,mem_range.mpr (by omega)⟩,?_⟩
        simp only [psi,offset,mul_zero,zero_add,Prod.mk.injEq]
        exact ⟨trivial,by omega⟩
      apply sub_nonpos.mpr
      apply sq_le_sq.mpr
      simp only [abs_eq_max_neg]
      omega
  rw [sum_image ha,sum_image hb] at ht
  simp only [F,phi,psi,sum_sub_distrib,sum_const,nsmul_eq_mul,hcard] at ht
  have he := energy (signed (d:=d) x) D
  have he' := energy (fun _ : Fin q => (0:ℤ)) R
  have hc : Fintype.card (W d) = 3^d := by simp [W]
  rw [hc] at he
  simp only [Fintype.card_fin,zero_pow (by decide : 2≠0),sum_const_zero,mul_zero,zero_add] at he'
  change 3*(∑ v ∈ A, (2*offset (signed x) D v+1)^2) = _ at he
  change 3*(∑ v ∈ B, (2*offset (fun _ => 0) R v+1)^2) = _ at he'
  have hh := second_moment d x
  have hp : 0 < (q:ℤ)*k*3^d := by positivity
  apply le_of_mul_le_mul_left _ hp
  unfold D at he
  unfold R at he'
  push_cast at he he'
  linarith only [he,he',ht,congrArg (fun z : ℤ => (q:ℤ)*k*z) hh]

#print axioms tagged
end GN53.Slots.Variance


