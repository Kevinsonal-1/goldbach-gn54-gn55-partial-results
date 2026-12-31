import Universal
namespace GN53.General
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000

def blocked (C : ℕ → ℕ → Prop) (A : Finset ℕ) (x : ℕ) :=
  A.filter fun y => x=y ∨ C x y ∨ C y x

lemma greedy {C : ℕ → ℕ → Prop} {D : ℕ} (t : ℕ) (A : Finset ℕ)
    (h : ∀ x ∈ A, (blocked C A x).card ≤ D+1) (ha : (D+1)*t < A.card) :
    ∃ Q ⊆ A, t < Q.card ∧ ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → ¬ C x y := by
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.zero_le _ |>.trans_lt ha)
  induction t generalizing A x with
  | zero =>
    exact ⟨{x},singleton_subset_iff.mpr hx,by simp,by simp⟩
  | succ t ih =>
    let L := A \ blocked C A x
    have hh : (D+1)*t < L.card := by
      have hsub : blocked C A x ⊆ A := filter_subset _ _
      have := h x hx
      rw [mul_add,mul_one] at ha
      unfold L
      rw [card_sdiff_of_subset hsub]
      omega
    have hs : L ⊆ A := sdiff_subset
    have hb : ∀ y ∈ L, (blocked C L y).card ≤ D+1 := by
      intro y hy
      exact (card_le_card (filter_subset_filter _ hs)).trans (h _ (hs hy))
    obtain ⟨z,hz⟩ := card_pos.mp (Nat.zero_le _ |>.trans_lt hh)
    obtain ⟨Q,hQ,hm,hgood⟩ := ih L hb hh z hz
    have hsep : ∀ y ∈ Q, x ≠ y ∧ ¬ C x y ∧ ¬ C y x := by
      intro y hy
      have ht := mem_sdiff.mp (hQ hy)
      simpa [blocked,ht.1] using ht.2
    have he : x ∉ Q := fun hx' => (hsep x hx').1 rfl
    refine ⟨insert x Q,insert_subset hx (hQ.trans hs),by rw [card_insert_of_notMem he]; omega,?_⟩
    intro y hy z hz hn
    rcases mem_insert.mp hy with hy0|hy1
    · subst y
      rcases mem_insert.mp hz with hz0|hz1
      · exact (hn hz0.symm).elim
      · exact (hsep z hz1).2.1
    · rcases mem_insert.mp hz with hz0|hz1
      · subst z
        exact (hsep y hy1).2.2
      · exact hgood _ hy1 _ hz1 hn

lemma digits {B d k X : ℕ} {x : ℕ → ℕ} (hw : Wide B d k X x)
    {f g : ℕ → ℕ} (hfg : ∀ i < d, f i ≤ B ∧ g i ≤ B)
    (hne : ∃ i < d, f i ≠ g i) (r : ℕ) (hr : B*(d*(2*X))+k ≤ r) (z : ℤ) :
    (k:ℤ) ≤ |(∑ i ∈ range d, (f i:ℤ) * x i) - (∑ i ∈ range d, (g i:ℤ) * x i) + z*r| := by
  rw [← sum_sub_distrib]
  simp_rw [← sub_mul]
  apply hw _ _ _ r hr
  · intro i hi
    have := hfg i hi
    rw [abs_le]
    omega
  · obtain ⟨i,hi,he⟩ := hne
    exact ⟨i,hi,by omega⟩

lemma distinct {B d k X : ℕ} {x : ℕ → ℕ} (hB : 0 < B) (hk : 0 < k)
    (hw : Wide B d k X x) {i j : ℕ} (hi : i < d) (hj : j < d) (hne : i ≠ j) :
    x i ≠ x j := by
  intro he
  have h := digits hw (f:=fun t => if i=t then 1 else 0) (g:=fun t => if j=t then 1 else 0)
    (by intro t _; split_ifs <;> omega) ⟨i,hi,by simp [hne.symm]⟩ _ le_rfl 0
  simp [mem_range.mpr hi,mem_range.mpr hj,he] at h
  omega

theorem robust {A E : Finset ℕ} {C : ℕ → ℕ → Prop} {B d k X D : ℕ}
    (hB : 0 < B) (hk : 0 < k) (hx : 2*k ≤ X)
    (hA : ∀ x ∈ A, X ≤ x ∧ x ≤ 2*X)
    (hC : ∀ x ∈ A \ E, (blocked C (A \ E) x).card ≤ D+1)
    (hn : k*((D+1)*need B d) < (A \ E).card) :
    ∃ x : ℕ → ℕ, (∀ i < d, x i ∈ A \ E) ∧
      (∀ i < d, ∀ j < d, i ≠ j → x i ≠ x j ∧ ¬ C (x i) (x j)) ∧ Wide B d k X x := by
  have hmap : ∀ x ∈ A \ E, x%k ∈ range k := fun x _ => mem_range.mpr (Nat.mod_lt x hk)
  obtain ⟨b,_,hb⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (n:=(D+1)*need B d) hmap (by rwa [card_range])
  let L := (A \ E).filter fun x => x%k=b
  have hL : L ⊆ A \ E := filter_subset _ _
  have hD : ∀ x ∈ L, (blocked C L x).card ≤ D+1 := fun x hx =>
    (card_le_card (filter_subset_filter _ hL)).trans (hC x (hL hx))
  obtain ⟨Q,hQ,hm,hfree⟩ := greedy (need B d) L hD hb
  have hqa : Q ⊆ A \ E := hQ.trans hL
  have hmod (x : ℕ) (hx : x ∈ Q) : x%k=b := (mem_filter.mp (hQ hx)).2
  obtain ⟨x,hx',hw⟩ := pooled hB hk hx (fun y hy => hA _ (mem_sdiff.mp (hqa hy)).1)
    (fun x hx y hy => (hmod x hx).trans (hmod y hy).symm) hm
  refine ⟨x,fun i hi => hqa (hx' i hi),?_,hw⟩
  intro i hi j hj hn
  have hd := distinct hB hk hw hi hj hn
  exact ⟨hd,hfree _ (hx' i hi) _ (hx' j hj) hd⟩

#print axioms robust
#print axioms digits
end
end GN53.General
