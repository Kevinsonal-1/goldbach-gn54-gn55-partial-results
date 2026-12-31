import HighEnergy
namespace GN53.Slots.High
open Finset Radial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

def Free (a d : ℕ) (p : ℕ → ℕ) : Prop :=
  ∀ c : ℕ → ℤ, (∀ i < d, |c i| ≤ 2) →
    (∑ i ∈ range d, c i * shift a (p i)) = 0 → ∀ i < d, c i = 0

lemma blocker {a d x : ℕ} {p : ℕ → ℕ} (hp : Free a d p)
    (he : ¬ Free a (d+1) (Function.update p d x)) :
    ∃ b ∈ Icc (-2:ℤ) 2, b ≠ 0 ∧ ∃ w : ℕ → ℤ, (∀ i < d, |w i| ≤ 2) ∧
      (∑ i ∈ range d, w i * shift a (p i)) + b * shift a x = 0 := by
  unfold Free at he
  push Not at he
  obtain ⟨w,hw,hz,i,hi,hne⟩ := he
  have h (j : ℕ) (hj : j < d) := hw j (by omega)
  rw [sum_range_succ,Function.update_self] at hz
  have hh : (∑ j ∈ range d, w j * shift a (Function.update p d x j)) =
      ∑ j ∈ range d, w j * shift a (p j) := by
    refine sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (mem_range.mp hj).ne]
  rw [hh] at hz
  refine ⟨w d,mem_Icc.mpr (abs_le.mp (hw d (by omega))),?_,w,h,hz⟩
  intro h0
  rw [h0,zero_mul,add_zero] at hz
  by_cases heq : i=d
  · exact hne (heq.symm ▸ h0)
  exact hne (hp w h hz i (by omega))

lemma low_rank {T : Finset ℕ} {a d h : ℕ} {p : ℕ → ℕ} {b : ℤ}
    (hb : b ≠ 0) (w : ℕ → ℕ → ℤ)
    (hw : ∀ x ∈ T, (∀ i < d, |w x i| ≤ 2) ∧
      (∑ i ∈ range d, w x i * shift a (p i)) + b * shift a x = 0) :
    (sums T h).card ≤ (4*h+1)^d := by
  let U := Icc (-(2*(h:ℤ))) (2*(h:ℤ))
  let W := fun (s : Finset ℕ) (j : Fin d) => ∑ x ∈ s, w x j
  let F := fun v : Fin d → ℤ => - ∑ j : Fin d, v j * shift a (p j)
  let G := fun t : ℕ => b*((t:ℤ)-h*a)
  have hi : Function.Injective G := by
    intro u v he
    have h' := mul_left_cancel₀ hb he
    omega
  have hs : (sums T h).image G ⊆ (Fintype.piFinset (fun _ : Fin d => U)).image F := by
    intro y hy
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hy
    obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
    obtain ⟨hst,hc⟩ := mem_powersetCard.mp hs
    refine mem_image.mpr ⟨W s,Fintype.mem_piFinset.mpr ?_,?_⟩
    · intro i
      have hh : |∑ x ∈ s, w x i| ≤ 2*(h:ℤ) := by
        apply le_trans (abs_sum_le_sum_abs _ _)
        refine (sum_le_sum (g:=fun _ => (2:ℤ)) (fun x hx => (hw x (hst hx)).1 i i.isLt)).trans ?_
        rw [sum_const,nsmul_eq_mul,hc,mul_comm]
      exact mem_Icc.mpr (abs_le.mp hh)
    · have h₁ : (∑ x ∈ s, ((∑ i ∈ range d, w x i * shift a (p i)) + b*shift a x)) = 0 :=
        sum_eq_zero fun x hx => (hw x (hst hx)).2
      rw [sum_add_distrib,← mul_sum] at h₁
      have hh : (∑ x ∈ s, shift a x) = ((total s:ℕ):ℤ) - h*a := by
        simp [shift,total,sum_sub_distrib,hc]
      rw [hh] at h₁
      unfold F W G
      simp_rw [sum_mul]
      rw [sum_comm]
      have hf (x : ℕ) : ∑ j : Fin d, w x j * shift a (p j) =
          ∑ i ∈ range d, w x i * shift a (p i) :=
        Fin.sum_univ_eq_sum_range (fun i => w x i * shift a (p i)) _
      simp_rw [hf]
      omega
  have hcard : U.card = 4*h+1 := by unfold U; rw [Int.card_Icc]; omega
  rw [← card_image_of_injective _ hi]
  exact (card_le_card hs).trans (card_image_le.trans (by simp [Fintype.card_piFinset,hcard]))

theorem independent {Q : Finset ℕ} {h r : ℕ} (hr : Rich Q h r) (a : ℕ) (t : ℕ)
    (ht : t ≤ r+1) : ∃ p : ℕ → ℕ, (∀ i < t, p i ∈ Q) ∧ Free a t p := by
  induction t with
  | zero => exact ⟨id,by simp,by simp [Free]⟩
  | succ d ih =>
    obtain ⟨p,hp,hf⟩ := ih (by omega)
    by_cases he : ∃ x ∈ Q, Free a (d+1) (Function.update p d x)
    · obtain ⟨x,hx,h⟩ := he
      refine ⟨_,?_,h⟩
      intro i hi
      by_cases h : i=d
      · simpa [h] using hx
      · simpa [Function.update_of_ne h] using hp i (by omega)
    push Not at he
    have hw := fun x hx => blocker hf (he x hx)
    choose! b hb hb' w hw' using hw
    have hQ : 0 < Q.card := by
      by_contra! hQ'
      have hs := hr ∅ (empty_subset Q) (by omega)
      have hs' : (sums ∅ h).card ≤ 1 := by
        have hsub : powersetCard h (∅:Finset ℕ) ⊆ (∅:Finset ℕ).powerset :=
          fun _ hv => mem_powerset.mpr (mem_powersetCard.mp hv).1
        exact card_image_le.trans ((card_le_card hsub).trans (by simp))
      exact hs.not_ge (hs'.trans (Nat.one_le_pow _ _ (by omega)))
    obtain ⟨u,_,hu⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (n:= (Q.card-1)/5) hb (by
        rw [show (Icc (-2:ℤ) 2).card = 5 by decide]; omega)
    let T := Q.filter fun x => b x = u
    change (Q.card-1)/5 < T.card at hu
    have hh := hr T (filter_subset _ _) (by omega)
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < T.card by omega)
    have hu' : u ≠ 0 := (mem_filter.mp hx).2 ▸ hb' x (mem_filter.mp hx).1
    have hl : (sums T h).card ≤ (4*h+1)^d := by
      apply low_rank (a:=a) (p:=p) hu' w
      intro y hy
      have hh' := hw' y (mem_filter.mp hy).1
      rwa [(mem_filter.mp hy).2] at hh'
    exact False.elim (hh.not_ge (hl.trans (Nat.pow_le_pow_right (by omega) (by omega))))

#print axioms independent
end
end GN53.Slots.High


