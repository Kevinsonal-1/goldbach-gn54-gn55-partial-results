import Popular12
import Select12
namespace GN53.Arc
open Finset
open scoped Classical
set_option maxHeartbeats 2000000

lemma aggregate {k n H B : ℕ} {A : Finset ℕ} (hk : 20≤k) (hp : 0<H)
    (hn : 16*k^2*H≤n) (hu : n≤B*H)
    (ha : A ⊆ pairs k n) (h₀ : ∀ x∈A, x<n)
    (hf : ∀ x∈A, Fast n B H x) (ht : ¬target k n) :
    A.card ≤ 3*k*(2*B+1)*3^(k/3-2) := by
  let J := Icc H (3*H)
  let R := (A ×ˢ J).filter fun c => Good k n H c.2 c.1
  have h₁ : A.card*H≤R.card*(2*B+1) := by
    have hm : Set.MapsTo Prod.fst (R:Set (ℕ×ℕ)) (A:Set ℕ) :=
      fun _ hx => (mem_product.mp (mem_filter.mp hx).1).1
    have h₂ (x : ℕ) (hx : x∈A) :
        (hits k n H x).card ≤ (R.filter fun a => a.1=x).card := by
      apply card_le_card_of_injOn (fun h => (x,h))
      · intro h hh
        obtain ⟨hj,hg⟩ := mem_filter.mp hh
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hx,hj⟩,hg⟩,rfl⟩
      exact fun _ _ _ _ he => (Prod.mk.inj he).2
    rw [card_eq_sum_card_fiberwise hm,sum_mul]
    exact (show A.card*H=∑ _∈A,H by simp).le.trans (sum_le_sum fun x hx =>
      (popular hk hp hn hu (hf _ hx)).trans (Nat.mul_le_mul_right _ (h₂ _ hx)))
  have h₂ : R.card ≤ 3*H*(k*3^(k/3-2)) := by
    have hm : Set.MapsTo Prod.snd (R:Set (ℕ×ℕ)) (J:Set ℕ) :=
      fun _ hx => (mem_product.mp (mem_filter.mp hx).1).2
    rw [card_eq_sum_card_fiberwise hm]
    refine (sum_le_sum (g:=fun _ => k*3^(k/3-2)) ?_).trans ?_
    · intro h hh
      let S := A.filter fun x => Good k n H h x
      have hb : (R.filter fun a => a.2=h).card ≤ S.card := by
        apply card_le_card_of_injOn Prod.fst
        · rintro ⟨x,y⟩ hx
          obtain ⟨hxy,he⟩ := mem_filter.mp hx
          change y=h at he
          subst y
          obtain ⟨hm,hg⟩ := mem_filter.mp hxy
          exact mem_filter.mpr ⟨(mem_product.mp hm).1,hg⟩
        intro a ha b hb he
        exact Prod.ext he ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
      refine hb.trans (le_of_not_gt (fun hbig => ht ?_))
      exact select hk hp hn (mem_Icc.mp hh) ((filter_subset _ _).trans ha)
        (fun x hx => h₀ x (mem_filter.mp hx).1) (fun x hx => (mem_filter.mp hx).2) hbig
    rw [sum_const,smul_eq_mul]
    apply Nat.mul_le_mul_right
    unfold J;rw [Nat.card_Icc];omega
  apply le_of_mul_le_mul_right _ hp
  exact h₁.trans ((Nat.mul_le_mul_right _ h₂).trans_eq (by ring))

def bound (k B : ℕ) := 3*k*(2*B+1)*3^(k/3-2) + (4*B+1)^2*(8*B^2+1)

theorem all_windows {k n H B : ℕ} (hk : 20≤k) (hkn : 2^k≤n) (hp : 0<H)
    (hn : 16*k^2*H≤n) (hu : n≤B*H) (ht : ¬target k n) :
    (pairs k n).card ≤ bound k B := by
  let A := pairs k n
  let S := A.filter (Slow n B)
  have hr := rare (A:=S) (n:=n) (B:=B) (fun x hx => (mem_filter.mp hx).2)
  have h₀ (x : ℕ) (hx : x∈A) : x<n := by
    have := mem_range.mp (mem_filter.mp hx).1
    omega
  have hf := aggregate (A:=A \ S) hk hp hn hu sdiff_subset
    (fun x hx => h₀ _ (mem_sdiff.mp hx).1)
    (fun x hx => (dichotomy hp hu (h₀ _ (mem_sdiff.mp hx).1)).resolve_left fun h =>
      (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,h⟩)) ht
  rw [card_sdiff_of_subset (show S⊆A from filter_subset _ _)] at hf
  unfold bound;change A.card ≤ _
  omega

#print axioms aggregate
#print axioms all_windows
end GN53.Arc
