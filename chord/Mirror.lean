import Concentration

set_option autoImplicit false
noncomputable section
namespace Chord
open Finset

def digit (d c i : ℕ) := if i ≤ c then c-i else d+c-i

def lo (d n : ℕ) := (n/2-1) % d
def hi (d n : ℕ) := (n/2-1) / d % d
def borrow (d n a : ℕ) :=
  if a ≤ lo d n then hi d n else digit d (hi d n) 1

def grid (d : ℕ) := (range d) ×ˢ (Ico d (2*d))

def tau (d n : ℕ) (z : ℕ × ℕ) :=
  (digit d (lo d n) z.1, d + digit d (borrow d n z.1) (z.2-d))

def address (d p : ℕ) := (L d p, R d p)

lemma digit_props {d c i : ℕ} (hc : c < d) (hi' : i < d) :
    digit d c i < d ∧ (digit d c i ≤ c ↔ i ≤ c) ∧ digit d c (digit d c i) = i ∧
    (digit d c i = i → 2*i = c ∨ 2*i = d+c) := by
  unfold digit
  split_ifs <;> omega

lemma borrow_lt {d : ℕ} (hd : 2 ≤ d) (n a : ℕ) : borrow d n a < d := by
  have h : hi d n < d := Nat.mod_lt _ (by omega)
  unfold borrow
  split
  · exact h
  · exact (digit_props h (by omega : 1 < d)).1

lemma tau_props {d : ℕ} (hd : 2 ≤ d) (n : ℕ) {z : ℕ × ℕ} (hz : z ∈ grid d) :
    tau d n z ∈ grid d ∧ tau d n (tau d n z) = z := by
  rcases z with ⟨a,j⟩
  obtain ⟨ha,hj⟩ := mem_product.mp hz
  have ha' := mem_range.mp ha
  obtain ⟨hj1,hj2⟩ := mem_Ico.mp hj
  have hc : lo d n < d := Nat.mod_lt _ (by omega)
  obtain ⟨hl,hiff,hll,_⟩ := digit_props hc ha'
  obtain ⟨hr,_,hrr,_⟩ := digit_props (borrow_lt hd n a) (by omega : j-d < d)
  have hb : borrow d n (digit d (lo d n) a) = borrow d n a := by simp only [borrow,hiff]
  constructor
  · exact mem_product.mpr ⟨mem_range.mpr hl,mem_Ico.mpr ⟨Nat.le_add_right _ _,by
      change d + digit d (borrow d n a) (j-d) < 2*d
      omega⟩⟩
  · simp only [tau,hb,hll,Nat.add_sub_cancel_left,hrr,Nat.add_sub_of_le hj1]

lemma digit_sum {d : ℕ} (hd : 0 < d) (a b : ℕ) :
    digit d ((a+b)%d) (a%d) = b%d ∧
    (a%d ≤ (a+b)%d ↔ a%d+b%d < d) := by
  have ha := Nat.mod_lt a hd
  have hb := Nat.mod_lt b hd
  have h := Nat.mod_add_mod_eq (a := a) (b := b) (c := d)
  unfold digit
  split_ifs at * <;> omega

lemma label_complement {n p : ℕ} (hp : p ∈ labels n) :
    n-p ∈ labels n ∧ n-(n-p) = p ∧ p/2+(n-p)/2 = n/2-1 := by
  obtain ⟨hp1,hp2⟩ := mem_filter.mp hp
  obtain ⟨hp3,hpp⟩ := mem_filter.mp hp1
  obtain ⟨hq3,hqq⟩ := mem_filter.mp hp2
  obtain ⟨hpl,hpu⟩ := mem_Ico.mp hp3
  have hql := (mem_Ico.mp hq3).1
  have hpodd := Nat.odd_iff.mp (hpp.odd_of_ne_two (by omega))
  have hqodd := Nat.odd_iff.mp (hqq.odd_of_ne_two (by omega))
  have he : n-(n-p) = p := by omega
  exact ⟨mem_filter.mpr ⟨hp2,he.symm ▸ hp1⟩,he,by omega⟩

lemma address_mem {d : ℕ} (hd : 0 < d) (p : ℕ) : address d p ∈ grid d :=
  mem_product.mpr ⟨mem_range.mpr (L_lt hd p),mem_Ico.mpr ⟨R_ge d p,R_lt hd p⟩⟩

lemma mirror_address {d n p : ℕ} (hd : 2 ≤ d) (hp : p ∈ labels n) :
    tau d n (address d p) = address d (n-p) := by
  have hd' : 0 < d := by omega
  have hab := (label_complement hp).2.2
  let a := p/2
  let b := (n-p)/2
  change a+b = n/2-1 at hab
  have hf : digit d (lo d n) (a%d) = b%d := by
    rw [lo,← hab]
    exact (digit_sum hd' a b).1
  have hb : borrow d n (a%d) = (a/d+b/d)%d := by
    unfold borrow lo hi
    rw [← hab,Nat.add_div hd']
    simp only [(digit_sum hd' a b).2]
    by_cases h : a%d + b%d < d
    · simp [h,not_le.mpr h]
    · rw [ite_eq_right h,ite_eq_left (not_lt.mp h)]
      have h1 := (digit_sum hd' 1 (a/d+b/d)).1
      rw [Nat.mod_eq_of_lt (by omega : 1 < d),add_comm 1] at h1
      exact h1
  change (digit d (lo d n) (a%d),d+digit d (borrow d n (a%d)) (d+a/d%d-d)) =
    (b%d,d+b/d%d)
  rw [hf,hb,Nat.add_sub_cancel_left,(digit_sum hd' (a/d) (b/d)).1]

def hits (d n : ℕ) (U : Finset (ℕ × ℕ)) :=
  ((labels n).filter fun p => address d p ∈ U).card

lemma hits_mirror {d : ℕ} (hd : 2 ≤ d) (n : ℕ) (U : Finset (ℕ × ℕ)) (hu : U ⊆ grid d) :
    hits d n (U.image (tau d n)) = hits d n U := by
  symm
  apply card_bij' (fun p _ => n-p) (fun p _ => n-p)
  · intro p hp
    obtain ⟨hp1,hp2⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨(label_complement hp1).1,mem_image.mpr ⟨_,hp2,mirror_address hd hp1⟩⟩
  · intro p hp
    obtain ⟨hp1,hp2⟩ := mem_filter.mp hp
    obtain ⟨z,hz,he⟩ := mem_image.mp hp2
    refine mem_filter.mpr ⟨(label_complement hp1).1,?_⟩
    rw [← mirror_address hd hp1,← he,(tau_props hd n (hu hz)).2]
    exact hz
  · exact fun _ hp => (label_complement (mem_filter.mp hp).1).2.1
  · exact fun _ hp => (label_complement (mem_filter.mp hp).1).2.1

lemma hits_single (d n : ℕ) (z : ℕ × ℕ) :
    hits d n {z} = cell d (labels n) z.1 z.2 := by
  rcases z with ⟨a,j⟩
  simp [hits,cell,address]

theorem mirror_cell {d : ℕ} (hd : 2 ≤ d) (n : ℕ) {z : ℕ × ℕ} (hz : z ∈ grid d) :
    cell d (labels n) (tau d n z).1 (tau d n z).2 = cell d (labels n) z.1 z.2 := by
  simpa only [image_singleton,hits_single] using
    hits_mirror hd n {z} (singleton_subset_iff.mpr hz)
#print axioms mirror_cell


def wt (d n : ℕ) (z : ℕ × ℕ) : ℝ := cell d (labels n) z.1 z.2
def volume (d n : ℕ) : ℝ := ∑ z ∈ grid d, wt d n z
def size (d : ℕ) : ℝ := (grid d).card
def variance (d n : ℕ) : ℝ :=
  size d * (∑ z ∈ grid d, (wt d n z)^2) - (volume d n)^2

lemma size_eq (d : ℕ) : size d = (d:ℝ)^2 := by
  unfold size grid
  rw [card_product,card_range,Nat.card_Ico,show 2*d-d = d by omega]
  push_cast
  ring

lemma sum_hits {d n : ℕ} (U : Finset (ℕ × ℕ)) :
    ∑ z ∈ U, wt d n z = (hits d n U : ℝ) := by
  have h := sum_fiberwise_of_maps_to
    (s := (labels n).filter fun p => address d p ∈ U) (g := address d)
    (t := U) (fun p hp => (mem_filter.mp hp).2) (fun _ => (1:ℕ))
  simp only [sum_const,smul_eq_mul,mul_one] at h
  unfold hits
  rw [← h,Nat.cast_sum]
  apply sum_congr rfl
  intro z hz
  unfold wt cell
  congr 2
  ext p
  simp only [mem_filter]
  have he : address d p = z ↔ L d p = z.1 ∧ R d p = z.2 := Prod.ext_iff
  rw [← he]
  by_cases hp : address d p = z
  · simp [hp,hz]
  · simp [hp]

lemma volume_eq {d : ℕ} (hd : 0 < d) (n : ℕ) :
    volume d n = ((labels n).card : ℝ) := by
  unfold volume
  rw [sum_hits,hits,filter_true_of_mem (fun p _ => address_mem hd p)]

lemma centered_product {α : Type} (G : Finset α) (f g : α → ℝ) :
    let m : ℝ := G.card
    let a := ∑ i ∈ G, f i
    let b := ∑ i ∈ G, g i
    (∑ i ∈ G, (m*f i-a)*(m*g i-b)) = m*(m*(∑ i ∈ G, f i*g i)-a*b) := by
  intro m a b
  calc
    _ = ∑ i ∈ G, (m^2*(f i*g i) - m*b*f i - m*a*g i + a*b) := by
      apply sum_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,
        ← mul_sum,sum_const,nsmul_eq_mul]
      change m^2 * (∑ i ∈ G, f i*g i) - m*b*a - m*a*b + m*(a*b) = _
      ring

lemma centered_cs {α : Type} (G : Finset α) (f g : α → ℝ) (h : 0 < (G.card:ℝ)) :
    let m : ℝ := G.card
    let a := ∑ i ∈ G, f i
    let b := ∑ i ∈ G, g i
    (m*(∑ i ∈ G, f i*g i)-a*b)^2 ≤
      (m*(∑ i ∈ G, (f i)^2)-a^2)*(m*(∑ i ∈ G, (g i)^2)-b^2) := by
  intro m a b
  have hs := sum_mul_sq_le_sq_mul_sq G (fun i => m*f i-a) (fun i => m*g i-b)
  have hfg := centered_product G f g
  have hff := centered_product G f f
  have hgg := centered_product G g g
  simp only [sq]
  simp only [sq] at hs
  rw [hfg,hff,hgg] at hs
  apply le_of_mul_le_mul_left _ (show 0 < m^2 by exact sq_pos_of_pos h)
  dsimp [m,a,b] at *
  linarith only [hs]


def bit (U : Finset (ℕ × ℕ)) (z : ℕ × ℕ) : ℝ := if z ∈ U then 1 else 0

lemma bit_sum {U G : Finset (ℕ × ℕ)} (hu : U ⊆ G) :
    ∑ z ∈ G, bit U z = (U.card : ℝ) := by
  unfold bit
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hu]
  simp

lemma bit_wt {d : ℕ} (n : ℕ) {U : Finset (ℕ × ℕ)} (hu : U ⊆ grid d) :
    ∑ z ∈ grid d, wt d n z * bit U z = (hits d n U : ℝ) := by
  simp only [bit,mul_ite,mul_one,mul_zero]
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hu,sum_hits]

lemma mirror_set {d : ℕ} (hd : 2 ≤ d) (n : ℕ) {U : Finset (ℕ × ℕ)} (hu : U ⊆ grid d) :
    U.image (tau d n) ⊆ grid d ∧ (U.image (tau d n)).card = U.card := by
  constructor
  · intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    exact (tau_props hd n (hu ha)).1
  · apply card_image_of_injOn
    intro a ha b hb he
    have ht := congrArg (tau d n) he
    rwa [(tau_props hd n (hu ha)).2,(tau_props hd n (hu hb)).2] at ht

theorem mirror_moment {d : ℕ} (hd : 2 ≤ d) (n : ℕ) {U : Finset (ℕ × ℕ)} (hu : U ⊆ grid d) :
    let s : ℝ := U.card
    let t : ℝ := (U ∩ U.image (tau d n)).card
    (size d * hits d n U - s * volume d n)^2 ≤
      variance d n * (size d * (s+t)/2 - s^2) := by
  intro s t
  let V := U.image (tau d n)
  let H := fun z => bit U z + bit V z
  obtain ⟨hv,hvc⟩ := mirror_set hd n hu
  have ht : ∑ z ∈ grid d, H z = 2*s := by
    unfold H V
    rw [sum_add_distrib,bit_sum hu,bit_sum hv,hvc,two_mul]
  have hsq : ∑ z ∈ grid d, (H z)^2 = 2*(s+t) := by
    have hsub : U ∩ V ⊆ grid d := (inter_subset_left.trans hu)
    calc
      _ = ∑ z ∈ grid d, (H z + 2 * bit (U ∩ V) z) := by
        apply sum_congr rfl
        intro z _
        by_cases h1 : z ∈ U <;> by_cases h2 : z ∈ V <;> norm_num [H,bit,h1,h2]
      _ = _ := by rw [sum_add_distrib,ht,← mul_sum,bit_sum hsub,mul_add]
  have hw : ∑ z ∈ grid d, wt d n z * H z = 2*(hits d n U : ℝ) := by
    simp only [H,V,mul_add,sum_add_distrib,bit_wt n hu,bit_wt n hv,hits_mirror hd n U hu,two_mul]
  have hm : 0 < size d := by rw [size_eq]; positivity
  have hcs := centered_cs (grid d) (wt d n) H hm
  change (size d * (∑ z ∈ grid d, wt d n z * H z) - volume d n * (∑ z ∈ grid d, H z))^2 ≤
    variance d n * (size d*(∑ z ∈ grid d, H z ^ 2)-(∑ z ∈ grid d, H z)^2) at hcs
  rw [ht,hsq,hw] at hcs
  linarith only [hcs]
#print axioms mirror_moment


lemma variance_nn (d n : ℕ) : 0 ≤ variance d n := by
  have h := sum_mul_sq_le_sq_mul_sq (grid d) (fun _ => (1:ℝ)) (wt d n)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at h
  exact sub_nonneg.mpr h

def Strong (d n k : ℕ) (α : ℝ) : Prop :=
  0 < volume d n - size d * budget d / k ∧
  variance d n * (size d / (α*k) - 1) < (volume d n - size d * budget d / k)^2

lemma moment_test {s t m w b V T k α : ℝ}
    (hs : k ≤ s) (hk : 0 < k) (ha : 0 < α) (ht : α*(s+t) ≤ 2*s)
    (hm : 0 < m) (hw : 0 ≤ w) (hv : 0 ≤ V)
    (h : (m*w-s*T)^2 ≤ V*(m*(s+t)/2-s^2))
    (h0 : 0 < T-m*b/k) (h1 : V*(m/(α*k)-1) < (T-m*b/k)^2) : b < w := by
  by_contra! hbad
  have hs' : 0 < s := hk.trans_le hs
  have hb := hw.trans hbad
  have hl : T-m*b/k ≤ T-m*w/s := by
    apply sub_le_sub_left
    gcongr
  have hu : (T-m*w/s)^2 ≤ V*(m/(α*k)-1) := by
    rw [show T-m*w/s = -(m*w-s*T)/s by field_simp; ring, div_pow,neg_sq]
    apply le_trans (div_le_div_of_nonneg_right h (sq_nonneg _))
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ hv
    have ht' : α*k*(s+t) ≤ 2*s^2 := by
      nlinarith only [mul_le_mul_of_nonneg_left ht hk.le,mul_le_mul_of_nonneg_left hs hs'.le]
    rw [div_le_iff₀ (sq_pos_of_pos hs')]
    have hh := mul_le_mul_of_nonneg_left ht' hm.le
    field_simp
    linarith only [hh]
  exact h1.not_ge ((pow_le_pow_left₀ h0.le hl 2).trans hu)

theorem safe_mask {d n k : ℕ} {α : ℝ} {U : Finset (ℕ × ℕ)}
    (hd : 2 ≤ d) (hu : U ⊆ grid d) (h : Strong d n k α)
    (hk : 0 < k) (hs : k ≤ U.card) (ha : 0 < α)
    (ht : α*((U.card:ℝ)+(U ∩ U.image (tau d n)).card) ≤ 2*(U.card:ℝ)) :
    d < 2*hits d n U := by
  have hm : 0 < size d := by rw [size_eq]; positivity
  have hh := moment_test (by exact_mod_cast hs : (k:ℝ) ≤ U.card) (by positivity)
    ha ht hm (by positivity : (0:ℝ) ≤ hits d n U) (variance_nn d n)
    (mirror_moment hd n hu) h.1 h.2
  unfold budget at hh
  have : d/2 < hits d n U := by exact_mod_cast hh
  omega

lemma safe_large {d n : ℕ} {U : Finset (ℕ × ℕ)}
    (hd : 2 ≤ d) (hu : U ⊆ grid d) (h : Strong d n (2*d-3) 1)
    (hs : 2*d-3 ≤ U.card) : d < 2*hits d n U := by
  apply safe_mask hd hu h (by omega) hs (by norm_num)
  have hi : ((U ∩ U.image (tau d n)).card:ℝ) ≤ U.card :=
    Nat.cast_le.mpr (card_le_card inter_subset_left)
  linarith

lemma safe_disjoint {d n : ℕ} {U : Finset (ℕ × ℕ)}
    (hd : 2 ≤ d) (hu : U ⊆ grid d) (h : Strong d n (d-1) 2)
    (hs : d-1 ≤ U.card) (he : Disjoint U (U.image (tau d n))) : d < 2*hits d n U := by
  apply safe_mask hd hu h (by omega) hs (by norm_num)
  simp [disjoint_iff_inter_eq_empty.mp he]


def rows (d v : ℕ) := (range d).erase v
def cols (d v : ℕ) := (Ico d (2*d)).erase v
def rowStrip (d v a : ℕ) := ({a} : Finset ℕ) ×ˢ cols d v
def colStrip (d v j : ℕ) := rows d v ×ˢ ({j} : Finset ℕ)
def candidates (d t : ℕ) := ({t/2, (d+t)/2} : Finset ℕ)

lemma candidates_size (d t : ℕ) : (candidates d t).card ≤ 2 := by
  unfold candidates
  rw [card_insert_eq_ite,card_singleton]
  split <;> omega

lemma fixed_row {d n a : ℕ} (hd : 2 ≤ d) (ha : a < d)
    (h : digit d (lo d n) a = a) : a ∈ candidates d (lo d n) := by
  have hc : lo d n < d := Nat.mod_lt _ (by omega)
  have := (digit_props hc ha).2.2.2 h
  simp only [candidates,mem_insert,mem_singleton]
  omega

lemma fixed_col {d n a j : ℕ} (hd : 2 ≤ d) (he : Even d) (hj : d ≤ j) (hj' : j < 2*d)
    (h : d + digit d (borrow d n a) (j-d) = j) : j-d ∈ candidates d (hi d n) := by
  have h1 := (digit_props (borrow_lt hd n a) (by omega : j-d < d)).2.2.2 (by omega)
  have hh : hi d n < d := Nat.mod_lt _ (by omega)
  obtain ⟨k,hk⟩ := he
  simp only [candidates,mem_insert,mem_singleton]
  unfold borrow digit at h1
  split_ifs at h1 <;> omega

lemma not_fixed_row_four {d n a : ℕ} (hd : 2 ≤ d) (he : Even d) (hn : 4 ∣ n)
    (hn' : 4 ≤ n) (ha : a < d) : digit d (lo d n) a ≠ a := by
  intro h
  have hc : lo d n < d := Nat.mod_lt _ (by omega)
  have ht := (digit_props hc ha).2.2.2 h
  have hmod : lo d n % 2 = (n/2-1)%2 := Nat.mod_mod_of_dvd _ (even_iff_two_dvd.mp he)
  obtain ⟨k,hk⟩ := he
  omega

def Exceptions (d n v : ℕ) : Prop :=
  (∀ a < d, a ≠ v → a ∈ candidates d (lo d n) → d < 2*hits d n (rowStrip d v a)) ∧
  (∀ j, d ≤ j → j < 2*d → j ≠ v → j-d ∈ candidates d (hi d n) →
    d < 2*hits d n (colStrip d v j))

lemma strip_safe {d n v : ℕ} (hd : 2 ≤ d) (he : Even d) (h : Strong d n (d-1) 2)
    (hex : Exceptions d n v) :
    (∀ a < d, a ≠ v → d < 2*hits d n (rowStrip d v a)) ∧
    (∀ j, d ≤ j → j < 2*d → j ≠ v → d < 2*hits d n (colStrip d v j)) := by
  constructor
  · intro a ha hav
    by_cases hc : a ∈ candidates d (lo d n)
    · exact hex.1 _ ha hav hc
    have hsub : rowStrip d v a ⊆ grid d := by
      intro z hz
      obtain ⟨h1,h2⟩ := mem_product.mp hz
      exact mem_product.mpr ⟨mem_range.mpr ((mem_singleton.mp h1).trans_lt ha),
        (mem_erase.mp h2).2⟩
    apply safe_disjoint hd hsub h
    · unfold rowStrip cols
      rw [card_product,card_singleton,one_mul,card_erase_eq_ite,Nat.card_Ico]
      split <;> omega
    · rw [disjoint_left]
      intro z hz hz'
      obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp hz'
      have hi : i = a := mem_singleton.mp (mem_product.mp hij).1
      subst i
      exact hc (fixed_row hd ha (mem_singleton.mp (mem_product.mp hz).1))
  · intro j hj hj' hjv
    by_cases hc : j-d ∈ candidates d (hi d n)
    · exact hex.2 _ hj hj' hjv hc
    have hsub : colStrip d v j ⊆ grid d := by
      intro z hz
      obtain ⟨h1,h2⟩ := mem_product.mp hz
      exact mem_product.mpr ⟨(mem_erase.mp h1).2,(mem_singleton.mp h2).symm ▸ mem_Ico.mpr ⟨hj,hj'⟩⟩
    apply safe_disjoint hd hsub h
    · unfold colStrip rows
      rw [card_product,card_singleton,mul_one,card_erase_eq_ite,card_range]
      split <;> omega
    · rw [disjoint_left]
      intro z hz hz'
      obtain ⟨⟨a,l⟩,hal,rfl⟩ := mem_image.mp hz'
      have hl : l = j := mem_singleton.mp (mem_product.mp hal).2
      subst l
      exact hc (fixed_col (a := a) hd he hj hj' (mem_singleton.mp (mem_product.mp hz).2))

def mask (d v : ℕ) (S : Finset ℕ) :=
  (grid d).filter fun z => z.1 ≠ v ∧ z.2 ≠ v ∧ ¬(z.1 ∈ S ↔ z.2 ∈ S)

lemma mask_hits {d : ℕ} (hd : 0 < d) (n v : ℕ) (S : Finset ℕ) :
    hits d n (mask d v S) = (crossing d v S (labels n)).card := by
  apply congrArg card
  ext p
  have hg : (L d p,R d p) ∈ grid d := address_mem hd p
  simp only [mask,crossing,mem_filter,address,hg,true_and]

lemma mask_card (d v : ℕ) (S : Finset ℕ) :
    (mask d v S).card =
    (rows d v ∩ S).card * (cols d v \ S).card +
    (rows d v \ S).card * (cols d v ∩ S).card := by
  let U := (rows d v ∩ S) ×ˢ (cols d v \ S)
  let V := (rows d v \ S) ×ˢ (cols d v ∩ S)
  have hm : mask d v S = U ∪ V := by
    ext z
    simp only [mask,U,V,rows,cols,grid,mem_filter,mem_product,mem_inter,mem_sdiff,
      mem_union,mem_erase]
    tauto
  have hdis : Disjoint U V := by
    rw [disjoint_left]
    intro z hz hz'
    exact (mem_sdiff.mp (mem_product.mp hz').1).2 (mem_inter.mp (mem_product.mp hz).1).2
  rw [hm,card_union_of_disjoint hdis]
  unfold U V
  rw [card_product,card_product]


lemma four_parts {d v : ℕ} (hv : v < 2*d) (S : Finset ℕ)
    (ha : 0 < (rows d v ∩ S).card) (hb : 0 < (rows d v \ S).card)
    (hx : 0 < (cols d v ∩ S).card) (hy : 0 < (cols d v \ S).card) :
    2*d-3 ≤ (mask d v S).card := by
  have hrows : (rows d v ∩ S).card + (rows d v \ S).card = (rows d v).card := by
    have := card_sdiff_add_card_inter (rows d v) S
    omega
  have hcols : (cols d v ∩ S).card + (cols d v \ S).card = (cols d v).card := by
    have := card_sdiff_add_card_inter (cols d v) S
    omega
  have htot : (rows d v).card + (cols d v).card = 2*d-1 := by
    unfold rows cols
    simp only [card_erase_eq_ite,mem_range,mem_Ico,card_range,Nat.card_Ico]
    split_ifs <;> omega
  have haux (i j : ℕ) (hi : 0 < i) (hj : 0 < j) : i+j ≤ i*j+1 := by
    nlinarith
  have h1 := haux _ _ ha hy
  have h2 := haux _ _ hb hx
  rw [mask_card]
  omega

lemma hits_mono {d n : ℕ} {U V : Finset (ℕ × ℕ)} (h : U ⊆ V) : hits d n U ≤ hits d n V := by
  apply card_le_card
  intro p hp
  exact mem_filter.mpr ⟨(mem_filter.mp hp).1,h (mem_filter.mp hp).2⟩

lemma column_check {d n v : ℕ}
    (hc : ∀ j, d ≤ j → j < 2*d → j ≠ v → d < 2*hits d n (colStrip d v j)) :
    SafeCol d v (labels n) := by
  intro j hj hj' hjv
  apply (hc j hj hj' hjv).trans_le
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro p hp
  obtain ⟨hp',h⟩ := mem_filter.mp hp
  obtain ⟨h1,h2⟩ := mem_product.mp h
  exact mem_filter.mpr ⟨hp',mem_singleton.mp h2,(mem_erase.mp h1).1⟩

lemma split_price {d n v : ℕ} {S : Finset ℕ} (hd : 2 ≤ d) (hv : v < 2*d)
    (hr : ∀ a < d, a ≠ v → d < 2*hits d n (rowStrip d v a))
    (h : Strong d n (2*d-3) 1) (hs : SplitRows d v S) :
    d < 2 * price d v (labels n) S := by
  obtain ⟨T,ht,hp⟩ := price_attained (by omega : 0 < d) v (labels n) S
  obtain ⟨⟨a,ha,hav,has⟩,⟨b,hb,hbv,hbs⟩⟩ := hs
  have hat := (ht a ha).mpr has
  have hbt := mt (ht b hb).mp hbs
  rw [← hp,← mask_hits (by omega : 0 < d)]
  by_cases hx : 0 < (cols d v ∩ T).card
  · by_cases hy : 0 < (cols d v \ T).card
    · apply safe_large hd (filter_subset _ _) h
      apply four_parts hv T _ _ hx hy
      · exact card_pos.mpr ⟨a,mem_inter.mpr ⟨mem_erase.mpr ⟨hav,mem_range.mpr ha⟩,hat⟩⟩
      · exact card_pos.mpr ⟨b,mem_sdiff.mpr ⟨mem_erase.mpr ⟨hbv,mem_range.mpr hb⟩,hbt⟩⟩
    · apply (hr b hb hbv).trans_le
      apply Nat.mul_le_mul_left
      apply hits_mono
      rintro ⟨i,j⟩ hz
      obtain ⟨hi,hj⟩ := mem_product.mp hz
      have hbi : i = b := mem_singleton.mp hi
      subst i
      have hjt : j ∈ T := by
        by_contra h'
        exact hy (card_pos.mpr ⟨j,mem_sdiff.mpr ⟨hj,h'⟩⟩)
      obtain ⟨hjv,hj'⟩ := mem_erase.mp hj
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr hb,hj'⟩,hbv,hjv,
        fun he => hbt (he.mpr hjt)⟩
  · apply (hr a ha hav).trans_le
    apply Nat.mul_le_mul_left
    apply hits_mono
    rintro ⟨i,j⟩ hz
    obtain ⟨hi,hj⟩ := mem_product.mp hz
    have hai : i = a := mem_singleton.mp hi
    subst i
    have hjt : j ∉ T := fun h' => hx (card_pos.mpr ⟨j,mem_inter.mpr ⟨hj,h'⟩⟩)
    obtain ⟨hjv,hj'⟩ := mem_erase.mp hj
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr ha,hj'⟩,hav,hjv,
      fun he => hjt (he.mp hat)⟩


lemma gap_zero (d v : ℕ) (C : Finset ℕ) : Gap d v C 0 := by
  intro g _
  rw [zero_mul]
  refine mul_nonneg (by unfold total; positivity) ?_
  apply sum_nonneg
  intro j _
  apply sub_nonneg.mpr
  by_cases h : (bucket d v C j).card = 0
  · rw [h,Nat.cast_zero,div_zero]
    unfold rowSum
    positivity
  · rw [div_le_iff₀ (by positivity : (0:ℝ) < (bucket d v C j).card)]
    have hcs := sum_mul_sq_le_sq_mul_sq (bucket d v C j) (fun p => g (L d p)) (fun _ => (1:ℝ))
    simpa only [rowSum,mul_one,one_pow,sum_const,nsmul_eq_mul] using hcs

lemma dim_even {n : ℕ} (hn : 65536 ≤ n) : Even (dim n) := by
  have h := dim_ge hn
  unfold dim at *
  generalize Nat.log 2 (Nat.log 2 n + 1) = k at *
  cases k with
  | zero => norm_num at h
  | succ k => rw [pow_succ]; exact even_iff_two_dvd.mpr (dvd_mul_left _ _)

def MirrorTest (d n v : ℕ) : Prop :=
  Strong d n (2*d-3) 1 ∧ Strong d n (d-1) 2 ∧ Exceptions d n v

lemma mirror_local {d n v : ℕ} (hd : 16 ≤ d) (he : Even d) (hv : v < 2*d)
    (hm : MirrorTest d n v) : SafeCol d v (labels n) ∧
      ∀ S, SplitRows d v S → d < 2*price d v (labels n) S := by
  obtain ⟨hr,hc⟩ := strip_safe (by omega : 2 ≤ d) he hm.2.1 hm.2.2
  exact ⟨column_check hc, fun _ hs => split_price (by omega) hv hr hm.1 hs⟩

theorem original_of_mirror
    (h : ∀ n, 65536 ≤ n → Even n → ∀ v < 2*dim n, MirrorTest (dim n) n v) : Original := by
  have ht : ∀ n, 65536 ≤ n → Even n → ∀ v < 2*dim n,
      2 * budget (dim n) < total (dim n) v (labels n) := by
    intro n hn he v hv
    have hq := (mirror_local (dim_ge hn) (dim_even hn) hv (h n hn he v hv)).1
    have h0 : 0 ≤ budget (dim n) := by unfold budget; positivity
    linarith [safe_total (dim_ge hn) hq]
  apply (original_iff_thin (fun _ _ => 0) ht (fun _ _ _ _ _ => gap_zero _ _ _)).mpr
  intro n hn he v hv
  obtain ⟨hq,hp⟩ := mirror_local (dim_ge hn) (dim_even hn) hv (h n hn he v hv)
  exact ⟨hq,fun S hs _ => hp S hs⟩
#print axioms original_of_mirror


def toCols (d : ℕ) (C J : Finset ℕ) (a : ℕ) :=
  C.filter fun p => L d p = a ∧ R d p ∈ J

def Core (d v : ℕ) (C K J : Finset ℕ) (r : ℕ) : Prop :=
  r ∈ K ∧ K ⊆ rows d v ∧ J ⊆ cols d v ∧
  (∀ a ∈ K, a = r ∨ forced d v C a r) ∧
  (∀ j ∈ J, d < 2*xmass d v C K j) ∧
  (∀ a ∈ rows d v, a ∉ K → d < 2*(toCols d C J a).card)

lemma mark_iff {a b : ℕ} {S : Finset ℕ} (h : mark S a = mark S b) :
    a ∈ S ↔ b ∈ S := by
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp_all [mark]

lemma core_price {d v r : ℕ} {C K J S : Finset ℕ} (hd : 0 < d)
    (hc : Core d v C K J r) (hs : SplitRows d v S) (hf : Flat d v C (mark S)) :
    d < 2*price d v C S := by
  obtain ⟨_,hK,hJ,hcore,hcol,hrow⟩ := hc
  obtain ⟨T,ht,hp⟩ := price_attained hd v C S
  by_contra! hb
  rw [← hp] at hb
  have hKeq : ∀ a ∈ K, a ∈ T ↔ r ∈ S := by
    intro a ha
    rw [ht a (mem_range.mp (mem_erase.mp (hK ha)).2)]
    rcases hcore a ha with h|h
    · rw [h]
    · exact mark_iff (hf a r h)
  have hJeq : ∀ j ∈ J, j ∈ T ↔ r ∈ S := by
    intro j hj
    by_contra h
    apply (hcol j hj).not_ge
    apply le_trans _ hb
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro p hp'
    obtain ⟨hp1,hp2⟩ := mem_filter.mp hp'
    obtain ⟨hp0,hpl,hpr,he⟩ := mem_filter.mp hp1
    refine mem_filter.mpr ⟨hp0,hpl,hpr,?_⟩
    rw [he,hKeq _ hp2]
    exact fun h' => h h'.symm
  have hall : ∀ a ∈ rows d v, a ∈ S ↔ r ∈ S := by
    intro a ha
    obtain ⟨hav,hda⟩ := mem_erase.mp ha
    rw [← ht a (mem_range.mp hda)]
    by_cases hk : a ∈ K
    · exact hKeq a hk
    by_contra h
    apply (hrow a ha hk).not_ge
    apply le_trans _ hb
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro p hp'
    obtain ⟨hp0,hpl,hpr⟩ := mem_filter.mp hp'
    refine mem_filter.mpr ⟨hp0,?_,(mem_erase.mp (hJ hpr)).1,?_⟩
    · exact hpl.symm ▸ hav
    · rw [hpl,hJeq _ hpr]
      exact h
  obtain ⟨⟨a,ha,hav,has⟩,⟨b,hb',hbv,hbs⟩⟩ := hs
  exact hbs ((hall b (mem_erase.mpr ⟨hbv,mem_range.mpr hb'⟩)).mpr
    ((hall a (mem_erase.mpr ⟨hav,mem_range.mpr ha⟩)).mp has))

def CoreTest (d n v : ℕ) :=
  SafeCol d v (labels n) ∧ ∃ K J r, Core d v (labels n) K J r

theorem original_of_mirror_or_core
    (h : ∀ n, 65536 ≤ n → Even n → ∀ v < 2*dim n,
      MirrorTest (dim n) n v ∨ CoreTest (dim n) n v) : Original := by
  have hq : ∀ n, 65536 ≤ n → Even n → ∀ v < 2*dim n, SafeCol (dim n) v (labels n) := by
    intro n hn he v hv
    rcases h n hn he v hv with h'|h'
    · exact (mirror_local (dim_ge hn) (dim_even hn) hv h').1
    · exact h'.1
  have ht : ∀ n, 65536 ≤ n → Even n → ∀ v < 2*dim n,
      2*budget (dim n) < total (dim n) v (labels n) := by
    intro n hn he v hv
    have h0 : 0 ≤ budget (dim n) := by unfold budget; positivity
    linarith [safe_total (dim_ge hn) (hq n hn he v hv)]
  apply (original_iff_thin (fun _ _ => 0) ht (fun _ _ _ _ _ => gap_zero _ _ _)).mpr
  intro n hn he v hv
  refine ⟨hq n hn he v hv,?_⟩
  intro S hs hthin
  rcases h n hn he v hv with h'|⟨_,K,J,r,hcore⟩
  · exact (mirror_local (dim_ge hn) (dim_even hn) hv h').2 S hs
  · exact core_price (lt_of_lt_of_le (by decide : 0 < 16) (dim_ge hn)) hcore hs hthin.1
#print axioms original_of_mirror_or_core


/-- A two-moment threshold for a finite list of nonnegative integer counts. -/
def profile (d : ℕ) (G : Finset ℕ) (f : ℕ → ℕ) : Prop :=
  let N : ℝ := G.card
  let B : ℝ := ∑ a ∈ G, (f a : ℝ)
  let E : ℝ := ∑ a ∈ G, (f a : ℝ)^2
  G = ∅ ∨ (N * budget d < B ∧ (N-1)*(N*E-B^2) < (B-N*budget d)^2)

theorem profile_bound {d a : ℕ} {G : Finset ℕ} {f : ℕ → ℕ}
    (h : profile d G f) (ha : a ∈ G) : d < 2*f a := by
  let N : ℝ := G.card
  let B : ℝ := ∑ i ∈ G, (f i : ℝ)
  let E : ℝ := ∑ i ∈ G, (f i : ℝ)^2
  have hn : 0 < N := Nat.cast_pos.mpr (card_pos.mpr ⟨a,ha⟩)
  have hc := centered_cs G (fun i => (f i : ℝ))
    (fun i => if i = a then (1:ℝ) else 0) hn
  have hv : (N*(f a:ℝ)-B)^2 ≤ (N*E-B^2)*(N-1) := by
    simp only [mul_ite,mul_one,mul_zero,ite_pow,one_pow,zero_pow (by decide : 2 ≠ 0),
      sum_ite_eq',ite_eq_left ha] at hc
    exact hc
  change G = ∅ ∨ (N * budget d < B ∧ (N-1)*(N*E-B^2) < (B-N*budget d)^2) at h
  rcases h with h|⟨h1,h2⟩
  · simp [h] at ha
  by_contra! hbad
  have hf : (f a : ℝ) ≤ budget d := by
    unfold budget
    exact_mod_cast (show f a ≤ d/2 by omega)
  have hle := sub_le_sub_left (mul_le_mul_of_nonneg_left hf hn.le) B
  have hsq := pow_le_pow_left₀ (sub_nonneg.mpr h1.le) hle 2
  linarith only [hsq,hv,h2]

def Aggregate (d n v : ℕ) (K J : Finset ℕ) (r : ℕ) : Prop :=
  let C := labels n
  r ∈ K ∧ K ⊆ rows d v ∧ J ⊆ cols d v ∧
  profile d (cols d v) (fun j => col d C j v) ∧
  profile d (K.erase r) (fun a => overlap d C a r v) ∧
  profile d J (xmass d v C K) ∧
  profile d (rows d v \ K) (fun a => (toCols d C J a).card)

lemma aggregate_core {d n v r : ℕ} {K J : Finset ℕ}
    (h : Aggregate d n v K J r) : CoreTest d n v := by
  obtain ⟨hr,hK,hJ,hc,ho,hj,ha⟩ := h
  refine ⟨?_,K,J,r,hr,hK,hJ,?_,fun j h' => profile_bound hj h',?_⟩
  · intro j hj1 hj2 hjv
    exact profile_bound (a := j) hc (mem_erase.mpr ⟨hjv,mem_Ico.mpr ⟨hj1,hj2⟩⟩)
  · intro a hak
    by_cases he : a = r
    · exact Or.inl he
    obtain ⟨hav,ha'⟩ := mem_erase.mp (hK hak)
    obtain ⟨hrv,hr'⟩ := mem_erase.mp (hK hr)
    exact Or.inr ⟨mem_range.mp ha',mem_range.mp hr',hav,hrv,
      profile_bound (a := a) ho (mem_erase.mpr ⟨he,hak⟩)⟩
  · intro a had hak
    exact profile_bound ha (mem_sdiff.mpr ⟨had,hak⟩)

theorem original_of_aggregates
    (h : ∀ n, 65536 ≤ n → Even n → ∀ v < 2*dim n,
      MirrorTest (dim n) n v ∨ ∃ K J r, Aggregate (dim n) n v K J r) : Original := by
  apply original_of_mirror_or_core
  intro n hn he v hv
  rcases h n hn he v hv with hm|⟨K,J,r,hs⟩
  · exact Or.inl hm
  · exact Or.inr (aggregate_core hs)

def stripFor (a : ℕ) (J : Finset ℕ) := ({a} : Finset ℕ) ×ˢ J

theorem reflected_bridge {d n a : ℕ} {J : Finset ℕ}
    (hd : 2 ≤ d) (ha : a < d) (hj : J ⊆ Ico d (2*d)) :
    let U := stripFor a J
    let V := U.image (tau d n)
    hits d n (U ∪ V) + hits d n (U ∩ V) = 2*(toCols d (labels n) J a).card := by
  intro U V
  have hu : U ⊆ grid d := by
    intro z hz
    obtain ⟨h1,h2⟩ := mem_product.mp hz
    exact mem_product.mpr ⟨mem_range.mpr ((mem_singleton.mp h1).trans_lt ha),hj h2⟩
  have ht : hits d n U = (toCols d (labels n) J a).card := by
    simp only [U,stripFor,hits,address,toCols,mem_product,mem_singleton]
  have h := hits_mirror hd n U hu
  have hsum : hits d n (U ∪ V) + hits d n (U ∩ V) = hits d n U + hits d n V := by
    let pick := fun W : Finset (ℕ × ℕ) => (labels n).filter (fun p => address d p ∈ W)
    have h1 : pick (U ∪ V) = pick U ∪ pick V := by
      ext p
      simp [pick,and_or_left]
    have h2 : pick (U ∩ V) = pick U ∩ pick V := by
      ext p
      simp only [pick,mem_filter,mem_inter]
      tauto
    change (pick (U ∪ V)).card + (pick (U ∩ V)).card = (pick U).card + (pick V).card
    rw [h1,h2,card_union_add_card_inter]
  change hits d n V = hits d n U at h
  rw [hsum,h,ht,two_mul]
#print axioms original_of_aggregates
#print axioms reflected_bridge
end Chord


namespace Chord
open Finset

def bridgeRegion (d : ℕ) (C G J : Finset ℕ) :=
  C.filter fun p => L d p ∈ G ∧ R d p ∈ J

def bridgePairs (d : ℕ) (C G J : Finset ℕ) :=
  let B := bridgeRegion d C G J
  (B ×ˢ B).filter fun z => L d z.1 = L d z.2

lemma bridge_first (d : ℕ) (C G J : Finset ℕ) :
    ∑ i ∈ G, (toCols d C J i).card = (bridgeRegion d C G J).card := by
  have hh := sum_fiberwise_of_maps_to (s := bridgeRegion d C G J) (t := G) (g := L d)
    (fun _ hp => (mem_filter.mp hp).2.1) (fun _ => (1:ℕ))
  simp only [sum_const,smul_eq_mul,mul_one] at hh
  rw [← hh]
  apply sum_congr rfl
  intro i hi
  apply congrArg card
  ext p
  by_cases h : L d p = i <;> simp [bridgeRegion,toCols,h,hi]

lemma bridge_second (d : ℕ) (C G J : Finset ℕ) :
    ∑ i ∈ G, (toCols d C J i).card ^ 2 = (bridgePairs d C G J).card := by
  have hh := sum_fiberwise_of_maps_to (s := bridgePairs d C G J) (t := G)
    (g := fun z => L d z.1)
    (fun _ hz => (mem_filter.mp (mem_product.mp (mem_filter.mp hz).1).1).2.1)
    (fun _ => (1:ℕ))
  simp only [sum_const,smul_eq_mul,mul_one] at hh
  rw [← hh]
  apply sum_congr rfl
  intro i hi
  rw [sq,← card_product]
  apply congrArg card
  ext z
  by_cases ha : L d z.1 = i
  · by_cases hb : L d z.2 = i
    · simp [bridgePairs,bridgeRegion,toCols,ha,hb,hi]
    · simp [bridgePairs,bridgeRegion,toCols,ha,hb,Ne.symm hb]
  · simp [toCols,ha]

theorem bridge_lower (d : ℕ) (C G J : Finset ℕ) {a : ℕ} (ha : a ∈ G) :
    let N : ℝ := G.card
    let B : ℝ := (bridgeRegion d C G J).card
    let E : ℝ := (bridgePairs d C G J).card
    B - Real.sqrt ((N-1)*(N*E-B^2)) ≤ N * (toCols d C J a).card := by
  intro N B E
  have hn : 0 < N := Nat.cast_pos.mpr (card_pos.mpr ⟨a,ha⟩)
  have hc := centered_cs G (fun i => ((toCols d C J i).card:ℝ))
    (fun i => if i = a then (1:ℝ) else 0) hn
  have hB : ∑ i ∈ G, ((toCols d C J i).card:ℝ) = B := by
    unfold B
    exact_mod_cast bridge_first d C G J
  have hE : ∑ i ∈ G, ((toCols d C J i).card:ℝ)^2 = E := by
    unfold E
    exact_mod_cast bridge_second d C G J
  have hv : (N*(toCols d C J a).card-B)^2 ≤ (N*E-B^2)*(N-1) := by
    simp only [mul_ite,mul_one,mul_zero,ite_pow,one_pow,zero_pow (by decide : 2 ≠ 0),
      sum_ite_eq',ite_eq_left ha,hB,hE] at hc
    exact hc
  rw [mul_comm (N-1)]
  have hsq := Real.sqrt_le_sqrt hv
  rw [Real.sqrt_sq_eq_abs] at hsq
  linarith [neg_le_abs (N*(toCols d C J a).card-B)]
#print axioms bridge_lower
end Chord

