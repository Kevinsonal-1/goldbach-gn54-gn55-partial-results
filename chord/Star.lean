import Signed
import Shift

set_option autoImplicit false
noncomputable section
namespace Chord
open Finset

def incident (d v : ℕ) := (grid d).filter (fun z => z.1 = v ∨ z.2 = v)

lemma mask_blocks (d v : ℕ) (S : Finset ℕ) :
    mask d v S = ((rows d v ∩ S) ×ˢ (cols d v \ S)) ∪
      ((rows d v \ S) ×ˢ (cols d v ∩ S)) := by
  ext z
  simp only [mask,rows,cols,grid,mem_filter,mem_product,mem_inter,mem_sdiff,
    mem_union,mem_erase]
  tauto

lemma rectangle_star {d : ℕ} {A B : Finset ℕ} {U : Finset (ℕ × ℕ)}
    (hd : 2 ≤ d) (hu : U ⊆ grid d) (hr : A ×ˢ B ⊆ U)
    (hc : (0 < A.card ∧ d/2 ≤ B.card) ∨ (0 < B.card ∧ d/2 ≤ A.card)) :
    ∃ t < 2*d, ∃ W ⊆ incident d t, W ⊆ U ∧ W.card = d/2 := by
  rcases hc with ⟨ha,hb⟩|⟨hb,ha⟩
  · obtain ⟨a,h⟩ := card_pos.mp ha
    obtain ⟨j,hj⟩ := card_pos.mp (by omega : 0 < B.card)
    have hat := mem_range.mp (mem_product.mp (hu (hr (mem_product.mpr ⟨h,hj⟩ : (a,j) ∈ A ×ˢ B)))).1
    obtain ⟨J,hs,he⟩ := exists_subset_card_eq hb
    have hsub : {a} ×ˢ J ⊆ U := (product_subset_product (singleton_subset_iff.mpr h) hs).trans hr
    refine ⟨a,by omega,_,?_,hsub,by rw [card_product,card_singleton,one_mul,he]⟩
    intro z hz
    exact mem_filter.mpr ⟨hu (hsub hz), Or.inl (mem_singleton.mp (mem_product.mp hz).1)⟩
  · obtain ⟨j,h⟩ := card_pos.mp hb
    obtain ⟨a,ha'⟩ := card_pos.mp (by omega : 0 < A.card)
    have hj := (mem_Ico.mp (mem_product.mp (hu (hr (mem_product.mpr ⟨ha',h⟩ : (a,j) ∈ A ×ˢ B)))).2).2
    obtain ⟨I,hs,he⟩ := exists_subset_card_eq ha
    have hsub : I ×ˢ {j} ⊆ U := (product_subset_product hs (singleton_subset_iff.mpr h)).trans hr
    refine ⟨j,hj,_,?_,hsub,by rw [card_product,card_singleton,mul_one,he]⟩
    intro z hz
    exact mem_filter.mpr ⟨hu (hsub hz), Or.inr (mem_singleton.mp (mem_product.mp hz).2)⟩

theorem Admissible.star {d : ℕ} {U : Finset (ℕ × ℕ)} (hd : 2 ≤ d) (hu : Admissible d U) :
    ∃ t < 2*d, ∃ W ⊆ incident d t, W ⊆ U ∧ W.card = d/2 := by
  have hsub := hu.sub
  obtain ⟨v,S,x,y,hv,hx,hxv,hxs,hy,hyv,hys,he⟩ := hu
  have hx' : 0 < (rows d v ∩ S).card ∨ 0 < (cols d v ∩ S).card := by
    by_cases h : x < d
    · exact Or.inl (card_pos.mpr ⟨x,mem_inter.mpr ⟨mem_erase.mpr ⟨hxv,mem_range.mpr h⟩,hxs⟩⟩)
    · exact Or.inr (card_pos.mpr ⟨x,mem_inter.mpr
        ⟨mem_erase.mpr ⟨hxv,mem_Ico.mpr ⟨by omega,hx⟩⟩,hxs⟩⟩)
  have hy' : 0 < (rows d v \ S).card ∨ 0 < (cols d v \ S).card := by
    by_cases h : y < d
    · exact Or.inl (card_pos.mpr ⟨y,mem_sdiff.mpr ⟨mem_erase.mpr ⟨hyv,mem_range.mpr h⟩,hys⟩⟩)
    · exact Or.inr (card_pos.mpr ⟨y,mem_sdiff.mpr
        ⟨mem_erase.mpr ⟨hyv,mem_Ico.mpr ⟨by omega,hy⟩⟩,hys⟩⟩)
  have hr : d-1 ≤ (rows d v \ S).card + (rows d v ∩ S).card := by
    rw [card_sdiff_add_card_inter,rows,card_erase_eq_ite,card_range]
    split <;> omega
  have hc : d-1 ≤ (cols d v \ S).card + (cols d v ∩ S).card := by
    rw [card_sdiff_add_card_inter,cols,card_erase_eq_ite,Nat.card_Ico]
    split <;> omega
  rw [mask_blocks] at he
  by_cases h : (0 < (rows d v ∩ S).card ∧ d/2 ≤ (cols d v \ S).card) ∨
      (0 < (cols d v \ S).card ∧ d/2 ≤ (rows d v ∩ S).card)
  · exact rectangle_star hd hsub (by rw [he]; exact subset_union_left) h
  · have h2 : (rows d v \ S) ×ˢ (cols d v ∩ S) ⊆ U := by rw [he]; exact subset_union_right
    apply rectangle_star hd hsub h2
    omega


def deficit (μ : ℝ) (f : ℕ × ℕ → ℝ) (z : ℕ × ℕ) := (max 0 (μ - f z))^2

theorem star_deficit {d n : ℕ} {U : Finset (ℕ × ℕ)} (hd : 2 ≤ d)
    (hu : Admissible d U) (hw : hits d n U ≤ d/2)
    {μ L : ℝ} (hl : 0 ≤ L) (hm : L ≤ μ) {f : ℕ × ℕ → ℝ}
    (hf : ∀ z ∈ grid d, f z ≤ L * wt d n z) :
    ∃ t < 2*d, budget d * (μ-L)^2 ≤ ∑ z ∈ incident d t, deficit μ f z := by
  obtain ⟨t,ht,W,hw1,hw2,hk⟩ := hu.star hd
  have hsum : (∑ z ∈ W, f z) ≤ L * budget d := by
    calc
      _ ≤ ∑ z ∈ W, L * wt d n z := sum_le_sum fun z hz => hf z (hu.sub (hw2 hz))
      _ = L * (hits d n W:ℝ) := by rw [← mul_sum,sum_hits]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by unfold budget; exact_mod_cast (hits_mono hw2).trans hw) hl
  have hpoint (z : ℕ × ℕ) : 2*(μ-L)*(μ - f z) - (μ-L)^2 ≤ deficit μ f z := by
    unfold deficit
    nlinarith only [sq_nonneg (max 0 (μ - f z) - (μ-L)),
      mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) (μ-f z)) (sub_nonneg.mpr hm)]
  refine ⟨t,ht,?_⟩
  calc
    _ ≤ ∑ z ∈ W, (2*(μ-L)*(μ - f z) - (μ-L)^2) := by
      rw [sum_sub_distrib,← mul_sum,sum_sub_distrib,sum_const,sum_const,
        nsmul_eq_mul,nsmul_eq_mul,hk]
      unfold budget at *
      nlinarith only [mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hm)]
    _ ≤ ∑ z ∈ W, deficit μ f z := sum_le_sum (fun z _ => hpoint z)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hw1 (fun _ _ _ => sq_nonneg _)

lemma cuts_failure {d n : ℕ} (hd : 2 ≤ d) (h : ¬Cuts d (labels n)) :
    ∃ U, Admissible d U ∧ hits d n U ≤ d/2 := by
  unfold Cuts at h
  push Not at h
  obtain ⟨v,hv,S,x,hx,hxv,hxs,y,hy,hyv,hys,hw⟩ := h
  refine ⟨mask d v S,⟨v,S,x,y,hv,hx,hxv,hxs,hy,hyv,hys,rfl⟩,?_⟩
  rw [mask_hits (by omega : 0 < d)]
  omega

theorem original_of_vertex
    (h : ∀ n : ℕ, 65536 ≤ n → Even n →
      ∃ (μ L : ℝ) (f : ℕ × ℕ → ℝ), 0 ≤ L ∧ L ≤ μ ∧
        (∀ z ∈ grid (dim n), f z ≤ L * wt (dim n) n z) ∧
        ∀ t < 2*dim n, (∑ z ∈ incident (dim n) t, deficit μ f z) <
          budget (dim n) * (μ-L)^2) : Original := by
  apply original_iff_arithmetic.mpr
  intro n hn he
  have hd : 2 ≤ dim n := (by decide : 2 ≤ 16).trans (dim_ge hn)
  by_contra hc
  obtain ⟨U,hu,hw⟩ := cuts_failure hd hc
  obtain ⟨μ,L,f,hl,hm,hf,ht⟩ := h n hn he
  obtain ⟨t,ht',hle⟩ := star_deficit hd hu hw hl hm hf
  exact (ht t ht').not_ge hle

theorem loss_count {d : ℕ} (hd : 2 ≤ d) (A E : Finset ℕ) (hs : E ⊆ A)
    (he : ∀ n ∈ E, ¬ Cuts d (labels n))
    {μ L : ℝ} (hl : 0 ≤ L) (hm : L ≤ μ) (f : ℕ → ℕ × ℕ → ℝ)
    (hf : ∀ n ∈ E, ∀ z ∈ grid d, f n z ≤ L * wt d n z) :
    (E.card:ℝ) * (budget d * (μ-L)^2) ≤
      ∑ n ∈ A, ∑ z ∈ grid d, deficit μ (f n) z := by
  rw [← nsmul_eq_mul,← sum_const]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs
    (fun _ _ _ => sum_nonneg (fun _ _ => sq_nonneg _)))
  apply sum_le_sum
  intro n hn
  obtain ⟨U,hu,hw⟩ := cuts_failure hd (he n hn)
  obtain ⟨t,_,hle⟩ := star_deficit hd hu hw hl hm (hf n hn)
  exact hle.trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _))
#print axioms star_deficit
#print axioms original_of_vertex
#print axioms loss_count


theorem arc_separation {h k q r : ℕ} (hh : 0 < h) (hm : h < 2^k)
    (hq : 0 < q) (hr : 0 < r) (hq4 : ¬4 ∣ q) (hr4 : ¬4 ∣ r)
    (a c : ℤ) {Y t : ℝ} (hy : 0 < Y)
    (h1 : |t - (a:ℝ)/q| ≤ 2 / (Y*q))
    (h2 : |t + (h:ℝ)/(2*2^k) - (c:ℝ)/r| ≤ 2 / (Y*r)) :
    Y ≤ 4*(2:ℝ)^k*(q+r) := by
  have h0 := shift_gap hh hm hq hr hq4 hr4 a c
  have h3 : 1 / (2*(2:ℝ)^k*q*r) ≤ 2 / (Y*q) + 2 / (Y*r) := by
    refine h0.trans ?_
    rw [show (a:ℝ)/q + (h:ℝ)/(2*2^k) - (c:ℝ)/r =
      - (t - (a:ℝ)/q) + (t + (h:ℝ)/(2*2^k) - (c:ℝ)/r) by ring]
    exact (abs_add_le _ _).trans (add_le_add (by rwa [abs_neg]) h2)
  field_simp at h3
  linarith only [h3]
#print axioms arc_separation

