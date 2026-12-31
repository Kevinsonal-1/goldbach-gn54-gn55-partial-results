import Arc12
namespace GN53.Arc
open Finset
open scoped Classical
set_option maxHeartbeats 1600000

def Slow (n B x : ℕ) := ∃ a b : ℤ, a≠0 ∧ |a|≤2*(B:ℤ) ∧ |b|≤2*(B:ℤ) ∧
    0≤a*x-b*n ∧ a*x-b*n≤8*(B:ℤ)^2

def Fast (n B H x : ℕ) := ∃ a b δ : ℤ, |a|≤2*(B:ℤ) ∧ 8*(B:ℤ)^2<δ ∧
    2*δ≤H ∧ a*x-b*n=δ

lemma dichotomy {n B H x : ℕ} (hp : 0<H) (hu : n≤B*H) (hx : x<n) :
    Slow n B x ∨ Fast n B H x := by
  let r := fun i => i*x%n
  let f := fun i => 2*r i/H
  have hn : 0<n := by omega
  have hm (i : ℕ) (_ : i∈range (2*B+1)) : f i∈range (2*B) := by
    apply mem_range.mpr
    refine (Nat.div_lt_iff_lt_mul hp).mpr ?_
    have := Nat.mod_lt (i*x) hn
    unfold r
    rw [mul_assoc];omega
  obtain ⟨c,_,hc⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (n:=1) hm (by simp)
  obtain ⟨u,hu',v,hv',hne⟩ := one_lt_card.mp hc
  let A := (range (2*B+1)).filter fun i => f i=c
  obtain ⟨u,hu',v,hv',hne,hr⟩ : ∃ u∈A,∃ v∈A,u≠v ∧ r v≤r u := by
    rcases le_total (r u) (r v) with h|h
    · exact ⟨v,hv',u,hu',hne.symm,h⟩
    exact ⟨u,hu',v,hv',hne,h⟩
  obtain ⟨hi,he⟩ := mem_filter.mp hu'
  obtain ⟨hj,hf⟩ := mem_filter.mp hv'
  have hu₀ := mem_range.mp hi
  have hv₀ := mem_range.mp hj
  have h₁ := Nat.lt_mul_div_succ (2*r u) hp
  have h₂ := Nat.div_mul_le_self (2*r v) H
  unfold f at he hf
  rw [he,mul_add,mul_one,mul_comm H] at h₁
  rw [hf] at h₂
  let a := (u:ℤ)-v
  let b := ((u*x/n:ℕ):ℤ)-(v*x/n:ℕ)
  let δ := (r u:ℤ)-r v
  have ha : |a|≤2*(B:ℤ) := by rw [abs_le];unfold a;omega
  have hb : |b|≤2*(B:ℤ) := by
    have h₃ (i : ℕ) : i*x/n ≤ i :=
      (Nat.div_le_div_right (Nat.mul_le_mul_left i hx.le)).trans_eq (Nat.mul_div_cancel i hn)
    have hu₁ := h₃ u
    have hv₁ := h₃ v
    have hu₂ : (0:ℤ) ≤ ((u*x/n:ℕ):ℤ) := Int.natCast_nonneg _
    have hv₂ : (0:ℤ) ≤ ((v*x/n:ℕ):ℤ) := Int.natCast_nonneg _
    rw [abs_le];unfold b;omega
  have heq : a*x-b*n=δ := by
    have h₃ (i : ℕ) : (r i:ℤ)+n*(i*x/n:ℕ)=(i:ℤ)*x := by
      exact_mod_cast Nat.mod_add_div (i*x) n
    unfold a b δ
    linarith only [h₃ u,h₃ v]
  rcases le_or_gt δ (8*(B:ℤ)^2) with h|h
  · refine Or.inl ⟨a,b,by unfold a;omega,ha,hb,?_,heq.le.trans h⟩
    rw [heq];unfold δ;omega
  exact Or.inr ⟨a,b,δ,ha,h,by unfold δ;omega,heq⟩

lemma rare {n B : ℕ} {A : Finset ℕ} (h : ∀ x∈A, Slow n B x) :
    A.card ≤ (4*B+1)^2*(8*B^2+1) := by
  unfold Slow at h
  choose! a b ha hu hv hl hs using h
  let f := fun x => (a x,b x,a x*x-b x*n)
  let S := Icc (-(2*(B:ℤ))) (2*(B:ℤ))
  let T := Icc (0:ℤ) (8*(B:ℤ)^2)
  have hm : A.card ≤ (S ×ˢ S ×ˢ T).card := by
    apply card_le_card_of_injOn f
    · intro x hx
      exact mem_product.mpr ⟨mem_Icc.mpr (abs_le.mp (hu _ hx)),mem_product.mpr
        ⟨mem_Icc.mpr (abs_le.mp (hv _ hx)),mem_Icc.mpr ⟨hl _ hx,hs _ hx⟩⟩⟩
    intro x hx y hy he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    obtain ⟨h₂,h₃⟩ := Prod.mk.inj h₂
    rw [←h₁,←h₂] at h₃
    exact_mod_cast mul_left_cancel₀ (ha _ hx) (sub_left_inj.mp h₃)
  have hS : S.card=4*B+1 := by unfold S;rw [Int.card_Icc];omega
  have hT : T.card=8*B^2+1 := by
    unfold T;rw [Int.card_Icc,sub_zero]
    have hh : (8:ℤ)*B^2+1=((8*B^2+1:ℕ):ℤ) := by push_cast;rfl
    rw [hh,Int.toNat_natCast]
  rw [card_product,card_product,hS,hT,←mul_assoc,←sq] at hm
  exact hm

#print axioms dichotomy
#print axioms rare
end GN53.Arc
