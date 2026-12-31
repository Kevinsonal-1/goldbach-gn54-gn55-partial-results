import Mathlib

set_option autoImplicit false
noncomputable section
namespace Chord
open Finset
open scoped ComplexConjugate

def z (i : ℕ) : ℂ := Complex.exp ((4:ℂ)^i*Complex.I)
def E (a : ℤ) : ℂ := Complex.exp (2 * (a:ℂ) * Complex.I)

lemma E_add (a b : ℤ) : E (a+b) = E a * E b := by
  simp only [E, Int.cast_add, mul_add, add_mul, Complex.exp_add]

@[simp] lemma E_zero : E 0 = 1 := by simp [E]

lemma E_inj : Function.Injective E := by
  intro a b h
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have hi := congrArg Complex.im hk
  simp at hi
  by_cases h0 : k = 0
  · subst k
    have : (a:ℝ) = b := by push_cast at hi; linarith
    exact_mod_cast this
  · exfalso
    apply irrational_pi.ne_rational (a-b) k
    rw [eq_div_iff (by exact_mod_cast h0)]
    push_cast
    linarith

@[simp] lemma zn (i : ℕ) : ‖z i‖ = 1 := by
  rw [z, Complex.norm_exp]
  have h : (4:ℂ)^i = ((4:ℝ)^i : ℝ) := by push_cast; rfl
  rw [h, Complex.mul_I_re, Complex.ofReal_im, neg_zero, Real.exp_zero]

lemma nz {x : ℂ} (hx : ‖x‖ = 1) : x ≠ 0 := by
  intro h
  simp [h] at hx

lemma zsq (i : ℕ) : z i * z i = E (4^i) := by
  rw [z, E, ← Complex.exp_add]
  push_cast
  congr 1
  ring

lemma zsep {i j : ℕ} (h : z i * z i = z j * z j) : i = j := by
  rw [zsq, zsq] at h
  exact (pow_right_strictMono₀ (by norm_num : (1:ℤ) < 4)).injective (E_inj h)

lemma inv_conj {a : ℂ} (ha : ‖a‖ = 1) : conj a = a⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, ha]
  norm_num

lemma dist_iff {a b x y : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖a-b‖ = ‖x-y‖ ↔ a/x = b/y ∨ a*x = b*y := by
  have h : ‖a-b‖ = ‖x-y‖ ↔ (a-b)*conj (a-b) = (x-y)*conj (x-y) := by
    rw [Complex.mul_conj, Complex.mul_conj, Complex.ofReal_inj,
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).symm
  rw [h, map_sub, map_sub, inv_conj ha, inv_conj hb, inv_conj hx, inv_conj hy,
    div_eq_div_iff (nz hx) (nz hy), ← sub_eq_zero (a := a*y), ← sub_eq_zero (a := a*x),
    ← mul_eq_zero, ← sub_eq_zero]
  have ha' := nz ha
  have hb' := nz hb
  have hx' := nz hx
  have hy' := nz hy
  rw [← mul_eq_zero_iff_left (show -(a*b*x*y) ≠ 0 by simp [ha',hb',hx',hy'])]
  apply iff_of_eq
  apply congrArg (fun w : ℂ => w = 0)
  field_simp
  ring

def A (f : ℕ → ℂ) (i : ℕ) := f i / z i
def B (f : ℕ → ℂ) (i : ℕ) := f i * z i

lemma AB (f : ℕ → ℂ) (i : ℕ) : B f i = A f i * E (4^i) := by
  rw [← zsq, A, B, ← mul_assoc, div_mul_cancel₀ _ (nz (zn i))]

def W (S : Finset ℕ) : ℤ := ∑ i ∈ S, (4:ℤ)^i

lemma wsmall {S : Finset ℕ} {m : ℕ} (h : ∀ i ∈ S, i < m) : W S < 4^m := by
  have hs : S ⊆ range m := fun i hi => mem_range.mpr (h i hi)
  have hl := sum_le_sum_of_subset_of_nonneg (f := fun i => (4:ℤ)^i) hs
    (fun _ _ _ => by positivity)
  have he := geom_sum_mul (4:ℤ) m
  unfold W
  linarith [show (0:ℤ) < 4^m by positivity]

lemma wlarge {S : Finset ℕ} {m : ℕ} (h : m ∈ S) : (4:ℤ)^m ≤ W S :=
  single_le_sum (f := fun i => (4:ℤ)^i) (fun _ _ => by positivity) h

lemma winj (m : ℕ) (S T : Finset ℕ) (hs : ∀ i ∈ S, i < m)
    (ht : ∀ i ∈ T, i < m) (he : W S = W T) : S = T := by
  induction m generalizing S T with
  | zero =>
    ext i
    exact iff_of_false (fun h => (Nat.not_lt_zero i) (hs i h))
      (fun h => (Nat.not_lt_zero i) (ht i h))
  | succ m ih =>
    have hm : m ∈ S ↔ m ∈ T := by
      constructor
      · intro h
        by_contra hn
        have h1 := wsmall (m := m) (S := T) (fun i hi => by
          have := ht i hi
          have : i ≠ m := by rintro rfl; contradiction
          omega)
        exact (wlarge h).not_gt (he.trans_lt h1)
      · intro h
        by_contra hn
        have h1 := wsmall (m := m) (S := S) (fun i hi => by
          have := hs i hi
          have : i ≠ m := by rintro rfl; contradiction
          omega)
        exact (wlarge h).not_gt (he.symm.trans_lt h1)
    have her : S.erase m = T.erase m := by
      apply ih
      · intro i hi
        obtain ⟨hi', his⟩ := mem_erase.mp hi
        specialize hs i his
        omega
      · intro i hi
        obtain ⟨hi', hit⟩ := mem_erase.mp hi
        specialize ht i hit
        omega
      · by_cases h : m ∈ S
        · unfold W at *
          rw [← add_sum_erase _ _ h, ← add_sum_erase T _ (hm.mp h)] at he
          exact add_left_cancel he
        · rw [erase_eq_of_notMem h, erase_eq_of_notMem (mt hm.mpr h), he]
    ext i
    by_cases hi : i = m
    · exact hi.symm ▸ hm
    · simpa [hi] using (show i ∈ S.erase m ↔ i ∈ T.erase m from by rw [her])

def Seen (S : Finset ℕ) (b x : ℂ) : Prop :=
  ∃ U ⊆ S, ∃ V ⊆ S, x = b * E (W U - W V)

lemma seen_mono {S T : Finset ℕ} {b x : ℂ} (h : Seen S b x) (hst : S ⊆ T) :
    Seen T b x := by
  obtain ⟨U,hu,V,hv,hx⟩ := h
  exact ⟨U,hu.trans hst,V,hv.trans hst,hx⟩

lemma seen_step {S : Finset ℕ} {b : ℂ} {f : ℕ → ℂ} {i : ℕ} (hi : i ∉ S)
    (h : Seen S b (A f i) ∨ Seen S b (B f i)) :
    Seen (insert i S) b (A f i) ∧ Seen (insert i S) b (B f i) := by
  rcases h with h|h
  · refine ⟨seen_mono h (subset_insert _ _), ?_⟩
    obtain ⟨U,hu,V,hv,hx⟩ := h
    refine ⟨insert i U,insert_subset_insert i hu,V,hv.trans (subset_insert _ _),?_⟩
    rw [AB, hx, mul_assoc, ← E_add]
    unfold W
    rw [sum_insert (fun h' => hi (hu h'))]
    congr 2
    ring
  · refine ⟨?_,seen_mono h (subset_insert _ _)⟩
    obtain ⟨U,hu,V,hv,hx⟩ := h
    refine ⟨U,hu.trans (subset_insert _ _),insert i V,insert_subset_insert i hv,?_⟩
    apply mul_right_cancel₀ (show E (4^i) ≠ 0 from Complex.exp_ne_zero _)
    rw [← AB, hx, mul_assoc, ← E_add]
    unfold W
    rw [sum_insert (fun h' => hi (hv h'))]
    congr 2
    ring

def Linked (n : ℕ) (f : ℕ → ℂ) : Prop :=
  ∀ v < n, ∀ S : Finset ℕ, ∀ x < n, x ≠ v → x ∈ S → ∀ y < n, y ≠ v → y ∉ S →
    ∃ i < n, i ≠ v ∧ i ∈ S ∧ ∃ j < n, j ≠ v ∧ j ∉ S ∧
      (A f i = A f j ∨ B f i = B f j)

lemma local_unique {n : ℕ} {f : ℕ → ℂ} (hl : Linked n f) (hu : ∀ i < n, ‖f i‖ = 1)
    {v x y : ℕ} (hv : v < n) (hx : x < n) (hxv : x ≠ v) (hbx : B f x = B f v)
    (hy : y < n) (hyv : y ≠ v) : A f y ≠ A f v := by
  classical
  let Good := fun S : Finset ℕ =>
    x ∈ S ∧ v ∉ S ∧ ∀ i ∈ S, Seen S (B f v) (A f i) ∧ Seen S (B f v) (B f i)
  let fam := (range n).powerset.filter Good
  have hstart : ({x} : Finset ℕ) ∈ fam := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr (mem_range.mpr hx)),
      mem_singleton_self _, by simp [Ne.symm hxv], ?_⟩
    intro i hi
    obtain rfl := mem_singleton.mp hi
    apply seen_step (notMem_empty _)
    right
    exact ⟨∅,Subset.rfl,∅,Subset.rfl,by simpa using hbx⟩
  obtain ⟨S,hs,hmax⟩ := exists_max_image fam card ⟨_,hstart⟩
  obtain ⟨hsn,hxs,hvs,hseen⟩ := mem_filter.mp hs
  have hys : y ∈ S := by
    by_contra hy'
    obtain ⟨i,_,_,his,j,hj,hjv,hjs,he⟩ := hl v hv S x hx hxv hxs y hy hyv hy'
    have hmem : insert j S ∈ fam := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset (mem_range.mpr hj)
        (mem_powerset.mp hsn)), mem_insert_of_mem hxs, by simp [Ne.symm hjv,hvs],?_⟩
      intro k hk
      rcases mem_insert.mp hk with rfl|hk
      · apply seen_step hjs
        rcases he with h|h
        · exact Or.inl (h ▸ (hseen i his).1)
        · exact Or.inr (h ▸ (hseen i his).2)
      · exact ⟨seen_mono (hseen k hk).1 (subset_insert _ _),
          seen_mono (hseen k hk).2 (subset_insert _ _)⟩
    specialize hmax _ hmem
    rw [card_insert_of_notMem hjs] at hmax
    omega
  intro he
  obtain ⟨U,hu',V,hv',he'⟩ := (hseen y hys).1
  rw [he, AB, mul_assoc, ← E_add] at he'
  have hnz : A f v ≠ 0 := div_ne_zero (nz (hu v hv)) (nz (zn v))
  have heq := E_inj (show E 0 = E (4^v + (W U - W V)) by
    apply mul_left_cancel₀ hnz
    rw [E_zero, mul_one]
    exact he')
  have hsub := mem_powerset.mp hsn
  have hsum : W (insert v U) = W V := by
    unfold W at *
    rw [sum_insert (fun h => hvs (hu' h))]
    omega
  have heUV := winj n (insert v U) V
    (fun i hi => mem_range.mp (insert_subset (mem_range.mpr hv) (hu'.trans hsub) hi))
    (fun i hi => mem_range.mp (hsub (hv' hi))) hsum
  exact hvs (hv' (heUV ▸ mem_insert_self v U))

set_option maxHeartbeats 1200000 in
lemma linked_rigid {n : ℕ} {f : ℕ → ℂ} (hn : 3 ≤ n) (hl : Linked n f)
    (hu : ∀ i < n, ‖f i‖ = 1) :
    ∀ i < n, ∀ j < n, ‖f i-f j‖ = ‖z i-z j‖ := by
  classical
  intro i hi j hj
  apply (dist_iff (hu i hi) (hu j hj) (zn i) (zn j)).mpr
  change A f i = A f j ∨ B f i = B f j
  by_cases he : ∃ v < n, ∃ x < n, x ≠ v ∧ B f x = B f v
  · obtain ⟨v,hv,x,hx,hxv,hbx⟩ := he
    have hall : ∀ y < n, B f y = B f v := by
      intro y hy
      by_contra h
      have hyx : y ≠ x := fun ey => h (ey.symm ▸ hbx)
      let S := (range n).filter (fun a => B f a = B f v)
      obtain ⟨a,ha,hax,has,b,hb,_,hbs,hc⟩ := hl x hx S v hv hxv.symm
        (mem_filter.mpr ⟨mem_range.mpr hv,rfl⟩) y hy hyx (fun h' => h (mem_filter.mp h').2)
      have hav : B f a = B f v := (mem_filter.mp has).2
      have hba : b ≠ a := fun e => hbs (e.symm ▸ has)
      apply hbs
      refine mem_filter.mpr ⟨mem_range.mpr hb, Eq.trans ?_ hav⟩
      exact (hc.resolve_left (fun he' => local_unique hl hu ha hx hax.symm
        (hbx.trans hav.symm) hb hba he'.symm)).symm
    exact Or.inr ((hall i hi).trans (hall j hj).symm)
  · left
    by_contra h
    obtain ⟨v,hv,hiv,hjv⟩ : ∃ v < n, i ≠ v ∧ j ≠ v := by
      by_cases h0 : i ≠ 0 ∧ j ≠ 0
      · exact ⟨0,by omega,h0⟩
      by_cases h1 : i ≠ 1 ∧ j ≠ 1
      · exact ⟨1,by omega,h1⟩
      exact ⟨2,by omega,by omega,by omega⟩
    let S := (range n).filter (fun a => A f i = A f a)
    obtain ⟨a,ha,_,has,b,hb,_,hbs,hc⟩ := hl v hv S i hi hiv
      (mem_filter.mpr ⟨mem_range.mpr hi,rfl⟩) j hj hjv (fun h' => h (mem_filter.mp h').2)
    rcases hc with hab|hab
    · exact hbs (mem_filter.mpr ⟨mem_range.mpr hb, (mem_filter.mp has).2.trans hab⟩)
    · exact he ⟨b,hb,a,ha,fun e => hbs (e ▸ has),hab⟩

def L (d p : ℕ) := p/2 % d
def R (d p : ℕ) := d+p/2/d % d

lemma L_lt {d : ℕ} (hd : 0 < d) (p : ℕ) : L d p < d := Nat.mod_lt _ hd
lemma R_ge (d p : ℕ) : d ≤ R d p := Nat.le_add_right _ _
lemma R_lt {d : ℕ} (hd : 0 < d) (p : ℕ) : R d p < 2*d := by
  unfold R
  have := Nat.mod_lt (p/2/d) hd
  omega

def crossing (d v : ℕ) (S C : Finset ℕ) : Finset ℕ :=
  C.filter fun p => L d p ≠ v ∧ R d p ≠ v ∧ ¬(L d p ∈ S ↔ R d p ∈ S)

def Cuts (d : ℕ) (C : Finset ℕ) : Prop :=
  ∀ v < 2*d, ∀ S : Finset ℕ, ∀ x < 2*d, x ≠ v → x ∈ S →
    ∀ y < 2*d, y ≠ v → y ∉ S → d < 2*(crossing d v S C).card

def Rigid (d : ℕ) (C : Finset ℕ) : Prop :=
  ∀ D : Finset ℕ, 2*D.card ≤ d → ∀ f : ℕ → ℂ,
    (∀ i < 2*d, ‖f i‖ = 1) →
    (∀ p ∈ C \ D, ‖f (L d p)-f (R d p)‖ = ‖z (L d p)-z (R d p)‖) →
    ∀ i < 2*d, ∀ j < 2*d, ‖f i-f j‖ = ‖z i-z j‖

theorem rigid_of_cuts {d : ℕ} {C : Finset ℕ} (hd : 2 ≤ d) (hc : Cuts d C) :
    Rigid d C := by
  intro D hD f hu he
  apply linked_rigid (by omega) _ hu
  intro v hv S x hx hxv hxs y hy hyv hys
  have hw := hc v hv S x hx hxv hxs y hy hyv hys
  have hns : ¬ crossing d v S C ⊆ D := fun hs => by
    have := card_le_card hs
    omega
  obtain ⟨p,hp,hpd⟩ := not_subset.mp hns
  obtain ⟨hp',hlv,hrv,hcross⟩ := mem_filter.mp hp
  have hl : L d p < 2*d := by have := L_lt (by omega : 0 < d) p; omega
  have hr := R_lt (by omega : 0 < d) p
  have h := (dist_iff (hu _ hl) (hu _ hr) (zn _) (zn _)).mp (he p (mem_sdiff.mpr ⟨hp',hpd⟩))
  by_cases hm : L d p ∈ S
  · exact ⟨_,hl,hlv,hm,_,hr,hrv,fun h' => hcross (iff_of_true hm h'),h⟩
  · have hh : R d p ∈ S := by by_contra hh; exact hcross (iff_of_false hm hh)
    exact ⟨_,hr,hrv,hh,_,hl,hlv,hm,h.imp Eq.symm Eq.symm⟩

def flip (v : ℕ) (S : Finset ℕ) (i : ℕ) : ℂ :=
  if i ∈ S then z v * z v / z i else z i

@[simp] lemma flip_norm (v : ℕ) (S : Finset ℕ) (i : ℕ) :
    ‖flip v S i‖ = 1 := by unfold flip; split <;> simp

lemma flip_axis (v : ℕ) (S : Finset ℕ) : flip v S v = z v := by
  simp [flip, mul_div_cancel_right₀ _ (nz (zn v))]

lemma flip_in {v i : ℕ} {S : Finset ℕ} (h : i ∈ S ∨ i = v) :
    flip v S i * z i = z v * z v := by
  rcases h with h|rfl
  · simp [flip,h,div_mul_cancel₀ _ (nz (zn i))]
  · rw [flip_axis]

lemma flip_out {v i : ℕ} {S : Finset ℕ} (h : i ∉ S ∨ i = v) :
    flip v S i = z i := by
  rcases h with h|rfl
  · simp [flip,h]
  · rw [flip_axis]

theorem cuts_of_rigid {d : ℕ} {C : Finset ℕ} (hc : Rigid d C) : Cuts d C := by
  intro v hv S x hx hxv hxs y hy hyv hys
  by_contra! h
  have he : ∀ p ∈ C \ crossing d v S C,
      ‖flip v S (L d p) - flip v S (R d p)‖ = ‖z (L d p) - z (R d p)‖ := by
    intro p hp
    obtain ⟨hp',hpm⟩ := mem_sdiff.mp hp
    have hh : ¬ (L d p ≠ v ∧ R d p ≠ v ∧ ¬(L d p ∈ S ↔ R d p ∈ S)) :=
      fun h' => hpm (mem_filter.mpr ⟨hp',h'⟩)
    by_cases hm : (L d p ∈ S ∨ L d p = v) ∧ (R d p ∈ S ∨ R d p = v)
    · exact (dist_iff (flip_norm _ _ _) (flip_norm _ _ _) (zn _) (zn _)).mpr
        (Or.inr ((flip_in hm.1).trans (flip_in hm.2).symm))
    · have hl : L d p ∉ S ∨ L d p = v := by tauto
      have hr : R d p ∉ S ∨ R d p = v := by tauto
      rw [flip_out hl,flip_out hr]
  have hd := hc _ h _ (fun i _ => flip_norm v S i) he x hx y hy
  have he' := (dist_iff (flip_norm _ _ _) (flip_norm _ _ _) (zn _) (zn _)).mp hd
  rw [flip_out (Or.inl hys),div_self (nz (zn y)),div_eq_one_iff_eq (nz (zn x))] at he'
  have hfx := flip_in (v := v) (Or.inl hxs)
  rcases he' with he'|he'
  · rw [he'] at hfx
    exact hxv (zsep hfx)
  · exact hyv (zsep (he'.symm.trans hfx))

theorem rigid_iff_cuts {d : ℕ} {C : Finset ℕ} (hd : 2 ≤ d) :
    Rigid d C ↔ Cuts d C := ⟨cuts_of_rigid,rigid_of_cuts hd⟩

def primes (n : ℕ) := (Ico 3 n).filter Nat.Prime
def labels (n : ℕ) := (primes n).filter fun p => n-p ∈ primes n
def dim (n : ℕ) := 2^(Nat.log 2 (Nat.log 2 n + 1))

lemma dim_ge {n : ℕ} (hn : 65536 ≤ n) : 16 ≤ dim n := by
  have hk : 16 ≤ Nat.log 2 n + 1 :=
    le_trans (by decide : 16 ≤ Nat.log 2 65536 + 1)
      (Nat.add_le_add_right (Nat.log_mono_right hn) 1)
  exact le_trans (by decide : 16 ≤ (2:ℕ)^(Nat.log 2 16))
    (Nat.pow_le_pow_right (by decide) (Nat.log_mono_right hk))

def Arithmetic : Prop :=
  ∀ n : ℕ, 65536 ≤ n → Even n → Cuts (dim n) (labels n)

def Original : Prop := by
  classical
  exact
    ∀ n : ℕ, 65536 ≤ n → Even n →
      let P := (Finset.Ico 3 n).filter Nat.Prime
      let k := Nat.log 2 n + 1
      let C := P.filter (fun p => n-p ∈ P)
      let d := 2^(Nat.log 2 k)
      let z := fun i : ℕ => Complex.exp ((4:ℂ)^i*Complex.I)
      ∀ D : Finset ℕ, 2*D.card ≤ d → ∀ f : ℕ → ℂ,
        (∀ i < 2*d, ‖f i‖ = 1) →
        (∀ p ∈ C \ D, let i := p/2%d; let j := d+p/2/d%d; ‖f i-f j‖ = ‖z i-z j‖) →
        ∀ i < 2*d, ∀ j < 2*d, ‖f i-f j‖ = ‖z i-z j‖

theorem original_iff_arithmetic : Original ↔ Arithmetic := by
  constructor
  · intro h n hn he
    exact cuts_of_rigid (h n hn he)
  · intro h n hn he
    exact rigid_of_cuts (le_trans (by decide : 2 ≤ 16) (dim_ge hn)) (h n hn he)
#print axioms original_iff_arithmetic

theorem row_except {d a v : ℕ} {C : Finset ℕ} (hd : 2 ≤ d) (h : Cuts d C)
    (ha : a < d) (hv : d ≤ v) (hv' : v < 2*d) :
    d < 2 * (C.filter (fun p => L d p = a ∧ R d p ≠ v)).card := by
  let y := if a = 0 then 1 else 0
  have hy : y < d ∧ y ≠ a := by unfold y; split <;> omega
  have hc := h v hv' {a} a (by omega) (by omega) (mem_singleton_self a)
    y (by omega) (by omega) (by simp [hy.2])
  refine hc.trans_le (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro p hp
  obtain ⟨hp',_,hr,he⟩ := mem_filter.mp hp
  have hne : R d p ≠ a := by have := R_ge d p; omega
  simp [hne] at he
  exact mem_filter.mpr ⟨hp',he,hr⟩

theorem row_lower {d a : ℕ} {C : Finset ℕ} (hd : 2 ≤ d) (h : Cuts d C)
    (ha : a < d) : d/2+2 ≤ (C.filter (fun p => L d p = a)).card := by
  have h0 := row_except hd h ha (le_refl d) (by omega)
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (C.filter (fun p => L d p = a ∧ R d p ≠ d)).card by omega)
  obtain ⟨hp',hl,_⟩ := mem_filter.mp hp
  have h1 := row_except hd h ha (R_ge d p) (R_lt (by omega) p)
  have h2 : (C.filter (fun q => L d q = a ∧ R d q ≠ R d p)).card <
      (C.filter (fun q => L d q = a)).card := by
    apply card_lt_card
    constructor
    · intro q hq
      obtain ⟨hq',hlq,_⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨hq',hlq⟩
    · intro hs
      exact (mem_filter.mp (hs (mem_filter.mpr ⟨hp',hl⟩))).2.2 rfl
  omega

theorem mass_lower {d : ℕ} {C : Finset ℕ} (hd : 2 ≤ d) (h : Cuts d C) :
    d*(d/2+2) ≤ C.card := by
  have he := sum_fiberwise_of_maps_to (s := C) (t := range d) (g := L d)
    (fun i _ => mem_range.mpr (L_lt (by omega) i)) (fun _ => (1:ℕ))
  simp only [sum_const,smul_eq_mul,mul_one] at he
  rw [← he]
  simpa using (sum_le_sum (s := range d)
    (f := fun _ => d/2+2) (g := fun a => (C.filter fun p => L d p = a).card)
    (fun _ ha => row_lower hd h (mem_range.mp ha)))

theorem original_mass (h : Original) (n : ℕ) (hn : 65536 ≤ n) (he : Even n) :
    dim n * (dim n/2+2) ≤ (labels n).card :=
  mass_lower (le_trans (by decide : 2 ≤ 16) (dim_ge hn))
    (original_iff_arithmetic.mp h n hn he)


theorem row_residue (h : Original) (n : ℕ) (hn : 65536 ≤ n) (he : Even n)
    (a : ℕ) (ha : a < dim n) :
    dim n/2+2 ≤ ((labels n).filter (fun p => p % (2*dim n) = 2*a+1)).card := by
  have hl := row_lower (le_trans (by decide : 2 ≤ 16) (dim_ge hn))
    (original_iff_arithmetic.mp h n hn he) ha
  refine hl.trans (card_le_card ?_)
  intro p hp
  obtain ⟨hp',hr⟩ := mem_filter.mp hp
  obtain ⟨hp'',_⟩ := mem_filter.mp hp'
  obtain ⟨hp3,hprime⟩ := mem_filter.mp hp''
  have hlo := (mem_Ico.mp hp3).1
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hprime.odd_of_ne_two (by omega))
  refine mem_filter.mpr ⟨hp',?_⟩
  unfold L at hr
  rw [Nat.mod_mul,hodd,hr,add_comm]

theorem large_goldbach (h : Original) (n : ℕ) (hn : 65536 ≤ n) (he : Even n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n := by
  have hs := original_mass h n hn he
  have hd := dim_ge hn
  have hp : 0 < (labels n).card :=
    lt_of_lt_of_le (Nat.mul_pos (by omega) (by omega)) hs
  obtain ⟨p,hp'⟩ := card_pos.mp hp
  obtain ⟨hp1,hp2⟩ := mem_filter.mp hp'
  have hp3 := (mem_Ico.mp (mem_filter.mp hp1).1).2
  exact ⟨p,n-p,(mem_filter.mp hp1).2,(mem_filter.mp hp2).2,by omega⟩

def cell (d : ℕ) (C : Finset ℕ) (a j : ℕ) :=
  (C.filter fun p => L d p = a ∧ R d p = j).card

def overlap (d : ℕ) (C : Finset ℕ) (a b v : ℕ) :=
  ∑ j ∈ (Ico d (2*d)).erase v, min (cell d C a j) (cell d C b j)

def col (d : ℕ) (C : Finset ℕ) (j v : ℕ) :=
  (C.filter fun p => R d p = j ∧ L d p ≠ v).card

lemma overlap_lower {d v a b : ℕ} {C S : Finset ℕ}
    (ha : a ≠ v) (hb : b ≠ v) (has : a ∈ S) (hbs : b ∉ S) :
    overlap d C a b v ≤ (crossing d v S C).card := by
  let T := (Ico d (2*d)).erase v
  let F := crossing d v S C
  have he := sum_fiberwise_of_maps_to (s := F.filter fun p => R d p ∈ T)
    (t := T) (g := R d) (fun _ h => (mem_filter.mp h).2) (fun _ => (1:ℕ))
  simp only [sum_const,smul_eq_mul,mul_one] at he
  apply le_trans _ (card_filter_le F (fun p => R d p ∈ T))
  rw [← he]
  apply sum_le_sum
  intro j hj
  have hjv := (mem_erase.mp hj).1
  by_cases hs : j ∈ S
  · apply le_trans (min_le_right _ _)
    apply card_le_card
    intro p hp
    obtain ⟨hp',hl,hr⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hp',?_⟩,hr.symm ▸ hj⟩,hr⟩
    rw [hl,hr]
    exact ⟨hb,hjv,fun h => hbs (h.mpr hs)⟩
  · apply le_trans (min_le_left _ _)
    apply card_le_card
    intro p hp
    obtain ⟨hp',hl,hr⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hp',?_⟩,hr.symm ▸ hj⟩,hr⟩
    rw [hl,hr]
    exact ⟨ha,hjv,fun h => hs (h.mp has)⟩


lemma col_lower {d v j : ℕ} {C S : Finset ℕ} (hd : 0 < d) (hj : j ≠ v)
    (h : ∀ a < d, a ≠ v → ¬(a ∈ S ↔ j ∈ S)) :
    col d C j v ≤ (crossing d v S C).card := by
  apply card_le_card
  intro p hp
  obtain ⟨hp',hr,hl⟩ := mem_filter.mp hp
  refine mem_filter.mpr ⟨hp',hl,?_⟩
  rw [hr]
  exact ⟨hj,h _ (L_lt hd p) hl⟩

theorem cuts_of_overlap {d : ℕ} {C : Finset ℕ} (hd : 2 ≤ d)
    (hr : ∀ a < d, ∀ b < d, a ≠ b → ∀ v < 2*d, d < 2*overlap d C a b v)
    (hq : ∀ j, d ≤ j → j < 2*d → ∀ v < 2*d, d < 2*col d C j v) :
    Cuts d C := by
  intro v hv S x hx hxv hxs y hy hyv hys
  by_cases h : ∃ a < d, a ≠ v ∧ a ∈ S
  · obtain ⟨a,ha,hav,has⟩ := h
    by_cases h' : ∃ b < d, b ≠ v ∧ b ∉ S
    · obtain ⟨b,hb,hbv,hbs⟩ := h'
      exact (hr a ha b hb (fun e => hbs (e ▸ has)) v hv).trans_le
        (Nat.mul_le_mul_left _ (overlap_lower hav hbv has hbs))
    · have hdy : d ≤ y := le_of_not_gt (fun hlt => h' ⟨y,hlt,hyv,hys⟩)
      apply (hq y hdy hy v hv).trans_le
      exact Nat.mul_le_mul_left _ (col_lower (by omega) hyv fun i hi hiv he =>
        h' ⟨i,hi,hiv,fun his => hys (he.mp his)⟩)
  · have hdx : d ≤ x := le_of_not_gt (fun hlt => h ⟨x,hlt,hxv,hxs⟩)
    apply (hq x hdx hx v hv).trans_le
    exact Nat.mul_le_mul_left _ (col_lower (by omega) hxv fun i hi hiv he =>
      h ⟨i,hi,hiv,he.mpr hxs⟩)


theorem cuts_of_cells {d : ℕ} {C : Finset ℕ} (hd : 3 ≤ d)
    (h : ∀ a < d, ∀ j, d ≤ j → j < 2*d → 0 < cell d C a j) : Cuts d C := by
  apply cuts_of_overlap (by omega)
  · intro a ha b hb _ v _
    let T := (Ico d (2*d)).erase v
    have hc : d-1 ≤ T.card := by
      unfold T
      rw [card_erase_eq_ite, Nat.card_Ico]
      split <;> omega
    have hh : T.card ≤ overlap d C a b v := by
      calc
        _ = ∑ _j ∈ T, (1:ℕ) := by simp
        _ ≤ _ := by
          apply sum_le_sum
          intro j hj
          obtain ⟨hj1,hj2⟩ := mem_Ico.mp (mem_erase.mp hj).2
          exact le_min (h a ha j hj1 hj2) (h b hb j hj1 hj2)
    omega
  · intro j hj hj' v _
    let T := (range d).erase v
    have hc : d-1 ≤ T.card := by
      unfold T
      rw [card_erase_eq_ite,card_range]
      split <;> omega
    have hh : T.card ≤ col d C j v := by
      let U := C.filter fun p => R d p = j ∧ L d p ≠ v
      change T.card ≤ U.card
      apply le_trans _ (card_image_le (f := L d) (s := U))
      apply card_le_card
      intro a ha
      obtain ⟨hav,ha'⟩ := mem_erase.mp ha
      obtain ⟨p,hp⟩ := card_pos.mp (h a (mem_range.mp ha') j hj hj')
      obtain ⟨hp',hl,hr⟩ := mem_filter.mp hp
      exact mem_image.mpr ⟨p,mem_filter.mpr ⟨hp',hr,hl.symm ▸ hav⟩,hl⟩
    omega

def FullResidues (n d : ℕ) := ∀ r < d*d, ∃ p ∈ labels n, p % (2*(d*d)) = 2*r+1

theorem cuts_of_full {d n : ℕ} (hd : 3 ≤ d) (h : FullResidues n d) :
    Cuts d (labels n) := by
  apply cuts_of_cells hd
  intro a ha j hj hj'
  have hld : j-d+1 ≤ d := by omega
  have hlt : a + d*(j-d) < d*d := by
    have hm := Nat.mul_le_mul_left d hld
    rw [Nat.mul_add,mul_one] at hm
    omega
  obtain ⟨p,hp,hr⟩ := h _ hlt
  have hb : p/2 % (d*d) = a + d*(j-d) := by
    rw [← Nat.mod_mul_right_div_self,hr]
    omega
  apply card_pos.mpr
  refine ⟨p,mem_filter.mpr ⟨hp,?_,?_⟩⟩
  · unfold L
    rw [← Nat.mod_mul_right_mod (p/2) d d,hb,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha]
  · unfold R
    rw [← Nat.mod_mul_right_div_self (p/2) d d,hb,Nat.add_mul_div_left _ _ (by omega),
      Nat.div_eq_of_lt ha]
    omega

theorem pointwise_of_full {n : ℕ} (hn : 65536 ≤ n) (h : FullResidues n (dim n)) :
    Rigid (dim n) (labels n) :=
  rigid_of_cuts (le_trans (by decide : 2 ≤ 16) (dim_ge hn))
    (cuts_of_full (le_trans (by decide : 3 ≤ 16) (dim_ge hn)) h)

#print axioms original_mass
#print axioms row_residue
#print axioms large_goldbach
#print axioms cuts_of_overlap
#print axioms pointwise_of_full
end Chord

