import Residue3

set_option autoImplicit false
noncomputable section
namespace Chord
open Finset

def lagSum (n : ℕ) (S : Finset ℕ) (F : ℕ → ℕ → ℝ) : ℝ :=
  ∑ h ∈ Icc 1 (n-6), ∑ p ∈ S.filter (fun p => p+h ∈ S), F p (p+h)

lemma positive_lags {n : ℕ} {S : Finset ℕ} (hs : S ⊆ labels n) (F : ℕ → ℕ → ℝ) :
    (∑ p ∈ S, ∑ q ∈ S, if p < q then F p q else 0) = lagSum n S F := by
  unfold lagSum
  simp only [sum_filter]
  rw [sum_comm (s := Icc 1 (n-6))]
  apply sum_congr rfl
  intro p hp
  rw [← sum_filter,← sum_filter]
  refine sum_bij' (fun q _ => q-p) (fun h _ => p+h) ?_ ?_ ?_ ?_ ?_
  · intro q hq
    obtain ⟨hq',hlt⟩ := mem_filter.mp hq
    have h1 := (label_bounds (hs hp)).1
    have h2 := (label_bounds (hs hq')).2.1
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,by rwa [Nat.add_sub_of_le hlt.le]⟩
  · intro h hh
    obtain ⟨hh',he⟩ := mem_filter.mp hh
    exact mem_filter.mpr ⟨he,Nat.lt_add_of_pos_right (mem_Icc.mp hh').1⟩
  · exact fun _ hq => Nat.add_sub_of_le (mem_filter.mp hq).2.le
  · exact fun _ _ => Nat.add_sub_cancel_left _ _
  · intro q hq
    rw [Nat.add_sub_of_le (mem_filter.mp hq).2.le]

lemma symmetric_lags {n : ℕ} {S : Finset ℕ} (hs : S ⊆ labels n)
    (F : ℕ → ℕ → ℝ) (hf : ∀ p q, F p q = F q p) :
    (∑ p ∈ S, ∑ q ∈ S, F p q) = (∑ p ∈ S, F p p) + 2*lagSum n S F := by
  have hb : (∑ p ∈ S, ∑ q ∈ S, if q < p then F p q else 0) = lagSum n S F := by
    rw [sum_comm,← positive_lags hs]
    apply sum_congr rfl
    intro p _
    apply sum_congr rfl
    intro q _
    rw [hf q p]
  calc
    _ = ∑ p ∈ S, ∑ q ∈ S, ((if q = p then F p p else 0) +
        (if p < q then F p q else 0) + (if q < p then F p q else 0)) := by
      apply sum_congr rfl
      intro p _
      apply sum_congr rfl
      intro q _
      rcases lt_trichotomy p q with h|h|h
      · simp [h,h.not_gt,h.ne']
      · subst q
        simp
      · simp [h,h.not_gt,h.ne]
    _ = _ := by
      simp only [sum_add_distrib]
      rw [hb,positive_lags hs]
      have ha : (∑ p ∈ S, ∑ q ∈ S, if q = p then F p p else 0) = ∑ p ∈ S, F p p := by
        apply sum_congr rfl
        intro p hp
        simp [hp]
      rw [ha]
      ring

def contrast (d n : ℕ) (G J : Finset ℕ) : ℝ :=
  ∑ h ∈ Icc 1 (n-6),
    ((if 2*d ∣ h then (G.card:ℝ) else 0) - 1) * ((quads d n G J h).card:ℝ)

theorem signed_collision (d n : ℕ) (G J : Finset ℕ) :
    let B : ℝ := (bridgeRegion d (labels n) G J).card
    let E : ℝ := (bridgePairs d (labels n) G J).card
    let N : ℝ := G.card
    N*E-B^2 = (N-1)*B + 2*contrast d n G J := by
  intro B E N
  let S := bridgeRegion d (labels n) G J
  have hsub : S ⊆ labels n := filter_subset _ _
  have h1 := symmetric_lags hsub (fun _ _ => (1:ℝ)) (fun _ _ => rfl)
  simp only [lagSum,sum_const,nsmul_eq_mul,mul_one] at h1
  change B*B = B + 2*∑ h ∈ Icc 1 (n-6), ((quads d n G J h).card:ℝ) at h1
  have h2 : E = B + 2*∑ h ∈ shifts d n, ((quads d n G J h).card:ℝ) := by
    unfold E B
    exact_mod_cast collision_exact d n G J
  have h3 : contrast d n G J = N * (∑ h ∈ shifts d n, ((quads d n G J h).card:ℝ)) -
      ∑ h ∈ Icc 1 (n-6), ((quads d n G J h).card:ℝ) := by
    unfold contrast shifts N
    simp only [sub_mul,ite_mul,zero_mul,one_mul,sum_sub_distrib,mul_sum,sum_filter,mul_ite,mul_zero]
  rw [h3,h2,sq,h1]
  ring

theorem signed_bad_rows (d n : ℕ) (G D J : Finset ℕ) (hs : D ⊆ G)
    (hb : ∀ a ∈ D, (toCols d (labels n) J a).card ≤ d/2) :
    let N : ℝ := G.card
    let k : ℝ := D.card
    let B : ℝ := (bridgeRegion d (labels n) G J).card
    N * budget d < B →
    k*(B - N*budget d)^2 ≤ (N-k)*((N-1)*B + 2*contrast d n G J) := by
  intro N k B
  have he := signed_collision d n G J
  dsimp only at he
  rw [← he,collision_exact,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sum]
  exact bad_rows_exact d n G D J hs hb
#print axioms signed_collision
#print axioms signed_bad_rows


def maskCount (d n : ℕ) (U : Finset (ℕ × ℕ)) (z : ℕ × ℕ) : ℝ :=
  bit U z + bit (U.image (tau d n)) z

def signedMask (d n : ℕ) (U : Finset (ℕ × ℕ)) (z : ℕ × ℕ) : ℝ :=
  2*(U.card:ℝ) - size d * maskCount d n U z

lemma signedMask_zero {d : ℕ} (hd : 2 ≤ d) (n : ℕ)
    {U : Finset (ℕ × ℕ)} (hu : U ⊆ grid d) :
    (∑ z ∈ grid d, signedMask d n U z) = 0 := by
  obtain ⟨hv,hc⟩ := mirror_set hd n hu
  unfold signedMask maskCount
  rw [sum_sub_distrib,sum_const,← mul_sum,sum_add_distrib,bit_sum hu,bit_sum hv,hc,
    nsmul_eq_mul,size]
  ring

lemma bit_labels (d n : ℕ) (U : Finset (ℕ × ℕ)) :
    (∑ p ∈ labels n, bit U (address d p)) = (hits d n U:ℝ) := by
  unfold bit hits
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]

def coeff (d n : ℕ) (U : Finset (ℕ × ℕ)) (p : ℕ) : ℝ :=
  signedMask d n U (address d p)

lemma coeff_moment {d : ℕ} (hd : 2 ≤ d) (n : ℕ)
    {U : Finset (ℕ × ℕ)} (hu : U ⊆ grid d) :
    (∑ p ∈ labels n, coeff d n U p) =
      2*((U.card:ℝ)*(labels n).card - size d * hits d n U) := by
  unfold coeff signedMask maskCount
  rw [sum_sub_distrib,sum_const,← mul_sum,sum_add_distrib,bit_labels,bit_labels,hits_mirror hd n U hu,
    nsmul_eq_mul]
  ring

lemma coeff_diag {d : ℕ} (hd : 2 ≤ d) (n : ℕ)
    {U : Finset (ℕ × ℕ)} (hu : U ⊆ grid d) :
    (∑ p ∈ labels n, coeff d n U p * coeff d n U p) ≤
      4*(U.card:ℝ)^2*(labels n).card + 4*size d ^ 2 * hits d n U := by
  calc
    _ ≤ ∑ p ∈ labels n, (4*(U.card:ℝ)^2 + 2*(size d)^2 * maskCount d n U (address d p)) := by
      apply sum_le_sum
      intro p _
      have h : 0 ≤ (U.card:ℝ)*size d := by rw [size_eq]; positivity
      unfold coeff signedMask maskCount bit
      split_ifs <;> nlinarith only [h,sq_nonneg (size d)]
    _ = _ := by
      unfold maskCount
      rw [sum_add_distrib,sum_const,← mul_sum,sum_add_distrib,bit_labels,bit_labels,hits_mirror hd n U hu,
        nsmul_eq_mul]
      ring

def maskContrast (d n : ℕ) (U : Finset (ℕ × ℕ)) : ℝ :=
  lagSum n (labels n) (fun p q => coeff d n U p * coeff d n U q)

theorem mask_square {d : ℕ} (hd : 2 ≤ d) (n : ℕ)
    {U : Finset (ℕ × ℕ)} (hu : U ⊆ grid d) :
    4*((U.card:ℝ)*(labels n).card - size d * hits d n U)^2 =
    (∑ p ∈ labels n, coeff d n U p * coeff d n U p) + 2*maskContrast d n U := by
  unfold maskContrast
  rw [← symmetric_lags (Subset.refl _) _ (fun _ _ => mul_comm _ _)]
  simp only [← mul_sum,← sum_mul,coeff_moment hd n hu]
  ring


theorem single_cut_obstruction {d : ℕ} (hd : 2 ≤ d) (n : ℕ)
    {U : Finset (ℕ × ℕ)} (hu : U ⊆ grid d) (hw : hits d n U ≤ d/2) :
    let s : ℝ := U.card
    let T : ℝ := (labels n).card
    let m := size d
    let b := budget d
    m*b ≤ s*T →
    4*(s*T - m*b)^2 ≤ 4*s^2*T + 4*m^2*b + 2*maskContrast d n U := by
  intro s T m b h
  have hw' : (hits d n U:ℝ) ≤ b := by
    unfold b budget
    exact_mod_cast hw
  have hm : 0 ≤ m := by unfold m; rw [size_eq]; positivity
  have hh := mul_le_mul_of_nonneg_left hw' hm
  calc
    _ ≤ 4*(s*T - m*hits d n U)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr h)
        (sub_le_sub_left hh _) _) (by norm_num)
    _ = _ := mask_square hd n hu
    _ ≤ _ := add_le_add_left ((coeff_diag hd n hu).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left hw' (by positivity)) _)) _

def SignedTest (d n : ℕ) (U : Finset (ℕ × ℕ)) : Prop :=
  let s : ℝ := U.card
  let T : ℝ := (labels n).card
  let m := size d
  let b := budget d
  m*b ≤ s*T ∧ 4*s^2*T + 4*m^2*b + 2*maskContrast d n U < 4*(s*T - m*b)^2

theorem original_of_signed
    (h : ∀ n : ℕ, 65536 ≤ n → Even n →
      ∀ v < 2*dim n, ∀ S : Finset ℕ, ∀ x < 2*dim n, x ≠ v → x ∈ S →
      ∀ y < 2*dim n, y ≠ v → y ∉ S →
      SignedTest (dim n) n (mask (dim n) v S)) : Original := by
  apply original_iff_arithmetic.mpr
  intro n hn he v hv S x hx hxv hxs y hy hyv hys
  have hd := dim_ge hn
  obtain ⟨ht,hr⟩ := h n hn he v hv S x hx hxv hxs y hy hyv hys
  by_contra! hle
  have hw : hits (dim n) n (mask (dim n) v S) ≤ dim n / 2 := by
    rw [mask_hits (by omega : 0 < dim n)]
    omega
  exact hr.not_ge (single_cut_obstruction (by omega : 2 ≤ dim n) n
    (filter_subset _ _) hw ht)
#print axioms signedMask_zero
#print axioms mask_square
#print axioms original_of_signed


lemma address_code (d t : ℕ) :
    (address d (2*t+1)).1 + d*((address d (2*t+1)).2 - d) = t % (d*d) := by
  simp only [address,L,R,show (2*t+1)/2 = t by omega,Nat.add_sub_cancel_left,Nat.mod_mul]

theorem progression_block {d q : ℕ} (hd : 0 < d) (hq : Nat.Coprime (d*d) q)
    (a : ℕ) (f : ℕ × ℕ → ℝ) :
    (∑ t ∈ range (d*d), f (address d (2*(a+q*t)+1))) = ∑ z ∈ grid d, f z := by
  let A := fun t : ℕ => address d (2*(a+q*t)+1)
  have hi : Set.InjOn A (range (d*d) : Set ℕ) := by
    intro i hi j hj he
    have h : a+q*i ≡ a+q*j [MOD d*d] := by
      change (a+q*i) % (d*d) = (a+q*j) % (d*d)
      rw [← address_code,← address_code]
      unfold A at he
      rw [he]
    have heq := Nat.ModEq.cancel_left_of_coprime hq (h.add_left_cancel' a)
    exact heq.eq_of_lt_of_lt (mem_range.mp hi) (mem_range.mp hj)
  have he : (range (d*d)).image A = grid d := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨t,_,rfl⟩ := mem_image.mp hz
      exact address_mem hd _
    · rw [card_image_of_injOn hi,card_range,grid,card_product,card_range,Nat.card_Ico]
      rw [show 2*d-d=d by omega]
  rw [← he,sum_image hi]

theorem coeff_block {d q : ℕ} (hd : 2 ≤ d) (hq : Nat.Coprime (d*d) q)
    (n a : ℕ) {U : Finset (ℕ × ℕ)} (hu : U ⊆ grid d) :
    (∑ t ∈ range (d*d), coeff d n U (2*(a+q*t)+1)) = 0 :=
  (progression_block (by omega : 0 < d) hq a (signedMask d n U)).trans (signedMask_zero hd n hu)
#print axioms coeff_block


theorem progression_remainder {d q : ℕ} (hd : 0 < d) (hq : Nat.Coprime (d*d) q)
    (a k : ℕ) (f : ℕ × ℕ → ℝ) (hf : (∑ z ∈ grid d, f z) = 0) :
    |∑ t ∈ range k, f (address d (2*(a+q*t)+1))| ≤ ∑ z ∈ grid d, |f z| := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk : k < d*d
    · rw [← progression_block hd hq a (fun z => |f z|)]
      exact (abs_sum_le_sum_abs _ _).trans
        (sum_le_sum_of_subset_of_nonneg (range_mono hk.le) (fun _ _ _ => abs_nonneg _))
    · let r := k - d*d
      have hr : r + d*d = k := Nat.sub_add_cancel (by omega)
      have hlt : r < k := by have : 0 < d*d := Nat.mul_pos hd hd; omega
      rw [← hr,sum_range_add]
      have he : (∑ t ∈ range (d*d), f (address d (2*(a+q*(r+t))+1))) = 0 := by
        simp only [mul_add q r,← add_assoc a (q*r)]
        exact (progression_block hd hq (a+q*r) f).trans hf
      rw [he,add_zero]
      exact ih r hlt

lemma signedMask_abs {d : ℕ} (hd : 2 ≤ d) (n : ℕ)
    {U : Finset (ℕ × ℕ)} (hu : U ⊆ grid d) :
    (∑ z ∈ grid d, |signedMask d n U z|) ≤ 4*U.card*size d := by
  obtain ⟨hv,hc⟩ := mirror_set hd n hu
  calc
    _ ≤ ∑ z ∈ grid d, (2*(U.card:ℝ) + size d * maskCount d n U z) := by
      apply sum_le_sum
      intro z _
      have h : 0 ≤ maskCount d n U z := by
        unfold maskCount bit
        split_ifs <;> norm_num
      unfold signedMask
      rw [size_eq]
      exact (abs_sub _ _).trans (by rw [abs_of_nonneg (by positivity : 0 ≤ 2*(U.card:ℝ)),
        abs_of_nonneg (by positivity : 0 ≤ (d:ℝ)^2 * maskCount d n U z)])
    _ = _ := by
      unfold maskCount
      rw [sum_add_distrib,sum_const,← mul_sum,sum_add_distrib,bit_sum hu,bit_sum hv,hc,
        nsmul_eq_mul,size]
      ring

theorem coeff_remainder {d q : ℕ} (hd : 2 ≤ d) (hq : Nat.Coprime (d*d) q)
    (n a k : ℕ) {U : Finset (ℕ × ℕ)} (hu : U ⊆ grid d) :
    |∑ t ∈ range k, coeff d n U (2*(a+q*t)+1)| ≤ 4*U.card*size d :=
  (progression_remainder (by omega : 0 < d) hq a k _ (signedMask_zero hd n hu)).trans
    (signedMask_abs hd n hu)
#print axioms coeff_remainder


def Admissible (d : ℕ) (U : Finset (ℕ × ℕ)) : Prop :=
  ∃ (v : ℕ) (S : Finset ℕ) (x y : ℕ), v < 2*d ∧
    x < 2*d ∧ x ≠ v ∧ x ∈ S ∧ y < 2*d ∧ y ≠ v ∧ y ∉ S ∧ U = mask d v S

def Weakest (d n : ℕ) (U : Finset (ℕ × ℕ)) : Prop :=
  Admissible d U ∧ ∀ V, Admissible d V → hits d n U ≤ hits d n V

lemma Admissible.sub {d : ℕ} {U : Finset (ℕ × ℕ)} (hu : Admissible d U) : U ⊆ grid d := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,rfl⟩ := hu
  exact filter_subset _ _

lemma singleton_admissible {d : ℕ} (hd : 2 ≤ d) {z : ℕ × ℕ} (hz : z ∈ grid d) :
    Admissible d (mask d z.2 {z.1}) := by
  obtain ⟨ha,hv⟩ := mem_product.mp hz
  obtain ⟨hv1,hv2⟩ := mem_Ico.mp hv
  have hr := mem_range.mp ha
  refine ⟨z.2,{z.1},z.1,if z.1 = 0 then 1 else 0,hv2,by omega,by omega,
    mem_singleton_self _,?_,?_,?_,rfl⟩
  · split <;> omega
  · split <;> omega
  · rw [mem_singleton]
    split <;> omega

theorem exists_weakest {d : ℕ} (hd : 2 ≤ d) (n : ℕ) : ∃ U, Weakest d n U := by
  classical
  have hg : (0,d) ∈ grid d :=
    mem_product.mpr ⟨mem_range.mpr (by omega),mem_Ico.mpr ⟨le_rfl,by omega⟩⟩
  let P := fun k : ℕ => ∃ U, Admissible d U ∧ hits d n U = k
  have hp : ∃ k, P k := ⟨_,_,singleton_admissible hd hg,rfl⟩
  obtain ⟨U,hu,he⟩ := Nat.find_spec hp
  exact ⟨U,hu,fun V hv => he.le.trans (Nat.find_min' hp ⟨V,hv,rfl⟩)⟩

lemma Admissible.lower {d : ℕ} (hd : 2 ≤ d) {U : Finset (ℕ × ℕ)} (hu : Admissible d U) :
    d-1 ≤ U.card := by
  obtain ⟨v,S,x,y,hv,hx,hxv,hxs,hy,hyv,hys,rfl⟩ := hu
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
  rw [mask_card]
  generalize (rows d v ∩ S).card = a, (rows d v \ S).card = b,
    (cols d v ∩ S).card = c, (cols d v \ S).card = e at *
  have h1 : 0 < a → e ≤ a*e := fun h => Nat.le_mul_of_pos_left _ h
  have h2 : 0 < b → c ≤ b*c := fun h => Nat.le_mul_of_pos_left _ h
  have h3 : 0 < c → b ≤ b*c := fun h => Nat.le_mul_of_pos_right _ h
  have h4 : 0 < e → a ≤ a*e := fun h => Nat.le_mul_of_pos_right _ h
  omega

lemma mask_average {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    (∑ z ∈ grid d, hits d n (mask d z.2 {z.1})) = (labels n).card*(d-1) := by
  have hd' : 0 < d := by omega
  unfold hits
  have hi (p : ℕ → Prop) [DecidablePred p] : ((labels n).filter p).card =
      (∑ x ∈ labels n, if p x then 1 else (0:ℕ)) := by simp
  simp only [hi]
  rw [sum_comm]
  suffices h : ∀ p ∈ labels n, (∑ z ∈ grid d,
      if address d p ∈ mask d z.2 {z.1} then 1 else (0:ℕ)) = d-1 by
    rw [sum_congr rfl h,sum_const,smul_eq_mul]
  intro p _
  have hl := L_lt hd' p
  have hr := R_ge d p
  have hr' := R_lt hd' p
  have he : (grid d).filter (fun z => address d p ∈ mask d z.2 {z.1}) =
      {L d p} ×ˢ ((Ico d (2*d)).erase (R d p)) := by
    ext z
    simp only [mask,mem_filter,address,grid,mem_product,mem_range,
      mem_Ico,mem_singleton,mem_erase]
    omega
  rw [sum_boole,he,card_product,card_singleton,one_mul,card_erase_of_mem
    (mem_Ico.mpr ⟨hr,hr'⟩),Nat.card_Ico,Nat.cast_id]
  omega


lemma Weakest.below_mean {d n : ℕ} (hd : 2 ≤ d) {U : Finset (ℕ × ℕ)} (hu : Weakest d n U) :
    size d * hits d n U ≤ (U.card:ℝ)*(labels n).card := by
  have hh : (grid d).card * hits d n U ≤ U.card*(labels n).card := by
    calc
      _ = ∑ _z ∈ grid d, hits d n U := by rw [sum_const,smul_eq_mul]
      _ ≤ ∑ z ∈ grid d, hits d n (mask d z.2 {z.1}) :=
        sum_le_sum fun _ hz => hu.2 _ (singleton_admissible hd hz)
      _ = (d-1)*(labels n).card := by rw [mask_average hd,mul_comm]
      _ ≤ _ := Nat.mul_le_mul_right _ (hu.1.lower hd)
  unfold size
  exact_mod_cast hh

def CriticalTest (d n : ℕ) (U : Finset (ℕ × ℕ)) : Prop :=
  let s : ℝ := U.card
  let T : ℝ := (labels n).card
  let m := size d
  let b := budget d
  m*b < s*T ∧
    (∑ p ∈ labels n, coeff d n U p * coeff d n U p) + 2*maskContrast d n U <
      4*(s*T - m*b)^2

theorem weakest_iff {d n : ℕ} (hd : 2 ≤ d) {U : Finset (ℕ × ℕ)} (hu : Weakest d n U) :
    CriticalTest d n U ↔ d < 2*hits d n U := by
  have hm : 0 < size d := by rw [size_eq]; positivity
  have hh := hu.below_mean hd
  unfold CriticalTest
  dsimp only
  rw [← mask_square hd n hu.1.sub]
  have hw : budget d < (hits d n U:ℝ) ↔ d < 2*hits d n U := by
    unfold budget
    rw [Nat.cast_lt]
    omega
  rw [← hw]
  conv_rhs => rw [← mul_lt_mul_iff_right₀ hm]
  constructor
  · rintro ⟨h1,h2⟩
    by_contra! he
    have h3 := pow_le_pow_left₀ (sub_nonneg.mpr h1.le) (sub_le_sub_left he
      ((U.card:ℝ)*(labels n).card)) 2
    linarith only [h2,h3]
  · intro h
    have h1 := h.trans_le hh
    refine ⟨h1,?_⟩
    have h2 := pow_lt_pow_left₀ (sub_lt_sub_left h ((U.card:ℝ)*(labels n).card))
      (sub_nonneg.mpr hh) (by decide : (2:ℕ) ≠ 0)
    linarith only [h2]

theorem original_iff_one_signed :
    Original ↔ ∀ n : ℕ, 65536 ≤ n → Even n →
      ∃ U, Weakest (dim n) n U ∧ CriticalTest (dim n) n U := by
  rw [original_iff_arithmetic]
  constructor
  · intro h n hn he
    have hd := dim_ge hn
    obtain ⟨U,hu⟩ := exists_weakest (by omega : 2 ≤ dim n) n
    refine ⟨U,hu,(weakest_iff (by omega) hu).mpr ?_⟩
    obtain ⟨v,S,x,y,hv,hx,hxv,hxs,hy,hyv,hys,rfl⟩ := hu.1
    rw [mask_hits (by omega : 0 < dim n)]
    exact h n hn he v hv S x hx hxv hxs y hy hyv hys
  · intro h n hn he v hv S x hx hxv hxs y hy hyv hys
    have hd := dim_ge hn
    obtain ⟨U,hu,ht⟩ := h n hn he
    have hw := (weakest_iff (by omega) hu).mp ht
    rw [← mask_hits (by omega : 0 < dim n)]
    exact hw.trans_le (Nat.mul_le_mul_left _ (hu.2 _ ⟨v,S,x,y,hv,hx,hxv,hxs,hy,hyv,hys,rfl⟩))
#print axioms mask_average
#print axioms weakest_iff
#print axioms original_iff_one_signed


theorem odd_progression {n q : ℕ} (hn : 65536 ≤ n) (hq : Odd q)
    (a k : ℕ) {U : Finset (ℕ × ℕ)} (hu : U ⊆ grid (dim n)) :
    |∑ t ∈ range k, coeff (dim n) n U (2*(a+q*t)+1)| ≤ 4*U.card*size (dim n) := by
  have hd := dim_ge hn
  have hc : Nat.Coprime (dim n) q := hq.coprime_two_left.pow_left _
  exact coeff_remainder (by omega) (hc.mul_left hc) n a k hu

lemma coeff_reflect {d n p : ℕ} (hd : 2 ≤ d) (hp : p ∈ labels n)
    {U : Finset (ℕ × ℕ)} (hu : U ⊆ grid d) : coeff d n U (n-p) = coeff d n U p := by
  let z := address d p
  have hz := address_mem (by omega : 0 < d) p
  have h1 : tau d n z ∈ U.image (tau d n) ↔ z ∈ U := by
    constructor
    · intro h
      obtain ⟨y,hy,he⟩ := mem_image.mp h
      have hh := congrArg (tau d n) he
      rw [(tau_props hd n (hu hy)).2,(tau_props hd n hz).2] at hh
      change y = z at hh
      exact hh ▸ hy
    · exact fun h => mem_image.mpr ⟨z,h,rfl⟩
  have h2 : z ∈ U.image (tau d n) ↔ tau d n z ∈ U := by
    constructor
    · intro h
      obtain ⟨y,hy,he⟩ := mem_image.mp h
      rw [← he,(tau_props hd n (hu hy)).2]
      exact hy
    · exact fun h => mem_image.mpr ⟨_,h,(tau_props hd n hz).2⟩
  unfold coeff signedMask maskCount bit
  rw [← mirror_address hd hp]
  change 2*(U.card:ℝ) - size d * ((if tau d n z ∈ U then 1 else 0) +
    (if tau d n z ∈ U.image (tau d n) then 1 else 0)) =
    2*(U.card:ℝ) - size d * ((if z ∈ U then 1 else 0) +
    (if z ∈ U.image (tau d n) then 1 else 0))
  simp only [h1,h2,add_comm]

lemma numeric_margin {s m T b c : ℝ} (ht : 512 ≤ T) (hb : 8 ≤ b) (hp : 0 < s*T)
    (ha : 15*(m*b) ≤ 4*(s*T)) (hc : c ≤ (s*T)^2) :
    4*s^2*T + 4*m^2*b + 2*c < 4*(s*T-m*b)^2 := by
  have h1 : 512*s^2*T ≤ (s*T)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left ht
      (mul_nonneg (sq_nonneg s) (by linarith only [ht] : 0 ≤ T))]
  have h2 : 8*m^2*b ≤ (m*b)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hb
      (mul_nonneg (sq_nonneg m) (by linarith only [hb] : 0 ≤ b))]
  have h3 : 15*(s*T-m*b) ≥ 11*(s*T) := by linarith only [ha]
  by_cases hm : 0 ≤ m*b
  · have h4 := pow_le_pow_left₀ (by positivity : 0 ≤ 11*(s*T)) h3 2
    have h5 := pow_le_pow_left₀ (by positivity : 0 ≤ 15*(m*b)) ha 2
    nlinarith only [h1,h2,h4,h5,hc,sq_pos_of_pos hp]
  · nlinarith only [h1,h2,hc,sq_pos_of_pos hp,sq_nonneg (m*b),
      mul_nonpos_of_nonneg_of_nonpos hp.le (le_of_not_ge hm)]

theorem bad_cut_large {d n : ℕ} (hd : 16 ≤ d) {U : Finset (ℕ × ℕ)}
    (hu : Admissible d U) (ht : 2*d^2 ≤ (labels n).card) (hw : hits d n U ≤ d/2) :
    ((U.card:ℝ)*(labels n).card)^2 < maskContrast d n U := by
  let T : ℝ := (labels n).card
  let s : ℝ := U.card
  have hs := hu.lower (by omega)
  have hs' : 0 < s := by unfold s; exact_mod_cast (by omega : 0 < U.card)
  have ht' : 512 ≤ T := by
    unfold T
    exact_mod_cast (by nlinarith : 512 ≤ (labels n).card)
  have hb : 8 ≤ budget d := by
    unfold budget
    exact_mod_cast (by omega : 8 ≤ d/2)
  have hp : 0 < s*T := mul_pos hs' (by linarith)
  have ha : 15*(size d * budget d) ≤ 4*(s*T) := by
    have hdb : 15*(d/2) ≤ 8*U.card := by omega
    have ha' : 15*(d^2*(d/2)) ≤ 4*(U.card*(labels n).card) := by
      nlinarith only [Nat.mul_le_mul_left (d^2) hdb,Nat.mul_le_mul_left U.card ht]
    unfold s T budget
    rw [size_eq]
    exact_mod_cast ha'
  have he := single_cut_obstruction (by omega : 2 ≤ d) n hu.sub hw
    (by change size d * budget d ≤ s*T; linarith only [ha,hp])
  by_contra! hc
  exact (numeric_margin ht' hb hp ha hc).not_ge he
#print axioms odd_progression
#print axioms coeff_reflect
#print axioms bad_cut_large

theorem original_of_one_bound
    (h : ∀ n : ℕ, 65536 ≤ n → Even n →
      2*(dim n)^2 ≤ (labels n).card ∧
      ∃ U, Weakest (dim n) n U ∧ maskContrast (dim n) n U ≤
        ((U.card:ℝ)*(labels n).card)^2) : Original := by
  apply original_iff_arithmetic.mpr
  intro n hn he v hv S x hx hxv hxs y hy hyv hys
  obtain ⟨ht,U,hu,hc⟩ := h n hn he
  have hd := dim_ge hn
  have hw : dim n / 2 < hits (dim n) n U := by
    by_contra! hb
    exact (bad_cut_large hd hu.1 ht hb).not_ge hc
  have hl := hu.2 (mask (dim n) v S) ⟨v,S,x,y,hv,hx,hxv,hxs,hy,hyv,hys,rfl⟩
  rw [mask_hits (by omega : 0 < dim n)] at hl
  omega
#print axioms original_of_one_bound
end Chord

