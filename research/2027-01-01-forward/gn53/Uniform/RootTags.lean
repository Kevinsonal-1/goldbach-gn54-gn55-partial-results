import FixedShifts
/- Each offset u contributes the integer tags n-u and n+(n-u).
   They are distinct before reduction. Exclude primes that identify two
   tags by counting the prime divisors of all positive differences. -/
namespace GN53.Slots.Energy
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
variable {U T : Finset ℕ} {n p k : ℕ}

def tags (n : ℕ) (U : Finset ℕ) :=
  (U.image fun u => n-u) ∪ (U.image fun u => n+(n-u))

def badPrimes (T : Finset ℕ) := (T ×ˢ T).biUnion fun w => (w.1-w.2).primeFactors

lemma tags_card (hu : ∀ u∈U, u<n) : (tags n U).card = 2*U.card := by
  have ha : Set.InjOn (fun u => n-u) (U : Set ℕ) := by
    intro x hx y hy he
    have := hu x hx
    have := hu y hy
    change n-x=n-y at he
    omega
  have hb : Set.InjOn (fun u => n+(n-u)) (U : Set ℕ) := by
    intro x hx y hy he
    exact ha hx hy (Nat.add_left_cancel he)
  have hd : Disjoint (U.image fun u => n-u) (U.image fun u => n+(n-u)) := by
    refine disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,he⟩ := mem_image.mp hy
    have := hu v hv
    omega
  unfold tags
  rw [card_union_of_disjoint hd,card_image_of_injOn ha,card_image_of_injOn hb,two_mul]

lemma bad_bound (ht : ∀ x∈T, x≤2^k) : (badPrimes T).card ≤ T.card^2 * k := by
  refine card_biUnion_le.trans ?_
  refine (sum_le_sum (g:=fun _ => k) ?_).trans_eq (by simp [sq])
  rintro ⟨x,y⟩ h
  change (x-y).primeFactors.card ≤ k
  by_cases he : x-y=0
  · simp [he]
  have hm : 2^(x-y).primeFactors.card ≤ (2:ℕ)^k := by
    rw [←prod_const]
    exact (prod_le_prod (fun i hi => (Nat.prime_of_mem_primeFactors hi).two_le)).trans
      ((Nat.le_of_dvd (Nat.pos_of_ne_zero he) (Nat.prod_primeFactors_dvd _)).trans
        ((Nat.sub_le x y).trans (ht _ (mem_product.mp h).1)))
  exact le_of_not_gt (fun h' => hm.not_gt (Nat.pow_lt_pow_right (by decide) h'))

lemma distinct_tags (hp : p.Prime) (hgood : p ∉ badPrimes T) :
    Set.InjOn (fun x => x%p) (T : Set ℕ) := by
  have hle (x y : ℕ) (hx : x ∈ T) (hy : y ∈ T) (he : x%p=y%p) : x≤y := by
    by_contra! h
    exact hgood (mem_biUnion.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,
      Nat.mem_primeFactors.mpr ⟨hp,(Nat.modEq_iff_dvd' h.le).mp he.symm,by
        change x-y≠0;omega⟩⟩)
  exact fun x hx y hy he => le_antisymm (hle x y hx hy he) (hle y x hy hx he.symm)

theorem roots_count (hu : ∀ u∈U, u<n) (hp : p.Prime)
    (hgood : p ∉ badPrimes (tags n U)) (b : ℕ) :
    (roots n b U p).card = 2*U.card := by
  let f : ℕ → ℕ := fun x => (b+n+x)%p
  have hf : Set.MapsTo f (range p : Set ℕ) (range p : Set ℕ) :=
    fun _ _ => mem_range.mpr (Nat.mod_lt _ hp.pos)
  have hi : Set.InjOn f (range p : Set ℕ) := by
    intro x hx y hy he
    exact (Nat.ModEq.add_left_cancel' (b+n) he).eq_of_lt_of_lt (mem_range.mp hx) (mem_range.mp hy)
  have ho := surjOn_of_injOn_of_card_le f hf hi le_rfl
  have ht (x u y : ℕ) (h : u∈U) :
      (b+x+u)%p = y%p ↔ f x = (y+(n-u))%p := by
    have hh := hu u h
    unfold f
    rw [show b+n+x=b+x+u+(n-u) by omega]
    exact ⟨fun h => Nat.ModEq.add_right (n-u) h,fun h => Nat.ModEq.add_right_cancel' (n-u) h⟩
  have he : (roots n b U p).image f = (tags n U).image (fun y => y%p) := by
    ext r
    constructor
    · intro hr
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
      obtain ⟨u,hu',h⟩ := (mem_filter.mp hx).2
      rcases h with h|h
      · refine mem_image.mpr ⟨n-u,mem_union_left _ (mem_image_of_mem _ hu'),?_⟩
        simpa using ((ht x u 0 hu').mp (by simpa using h)).symm
      exact mem_image.mpr ⟨n+(n-u),mem_union_right _ (mem_image_of_mem _ hu'),
        ((ht x u n hu').mp h).symm⟩
    intro hr
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hr
    obtain ⟨x,hx,he⟩ := ho (mem_range.mpr (Nat.mod_lt y hp.pos))
    refine mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,?_⟩,he⟩
    rcases mem_union.mp hy with h|h
    · obtain ⟨u,hu',rfl⟩ := mem_image.mp h
      exact ⟨u,hu',Or.inl (by simpa using (ht x u 0 hu').mpr (by simpa using he))⟩
    obtain ⟨u,hu',rfl⟩ := mem_image.mp h
    exact ⟨u,hu',Or.inr ((ht x u n hu').mpr he)⟩
  have hif : Set.InjOn f (roots n b U p : Set ℕ) :=
    fun _ i _ j => hi (mem_filter.mp i).1 (mem_filter.mp j).1
  rw [←card_image_of_injOn hif,he,card_image_of_injOn (distinct_tags hp hgood),tags_card hu]

#print axioms bad_bound
#print axioms roots_count
end
end GN53.Slots.Energy
