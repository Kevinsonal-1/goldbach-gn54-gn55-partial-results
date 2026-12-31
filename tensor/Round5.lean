import Mathlib

-- Partial results only. No claim of a universal witness.

namespace GN55
open Finset Matrix
noncomputable section

def skew (x y z : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, z, -y; -z, 0, x; y, -x, 0]

theorem wedge (x y z : ℝ) :
    ∃ u v : Fin 3 → ℝ, ∀ i j, skew x y z i j = u i * v j - v i * u j := by
  by_cases hx : x = 0
  · subst x
    refine ⟨![1,0,0], ![0,z,-y], ?_⟩
    intro i j
    fin_cases i <;> fin_cases j <;> simp [skew]
  · refine ⟨![-y/x,1,0], ![-z,0,x], ?_⟩
    intro i j
    fin_cases i <;> fin_cases j <;> simp [skew] <;> field_simp
    ring

abbrev Table := ℕ → ℕ → ℕ → ℝ
abbrev Factors := ℕ → ℕ → ℝ
abbrev Ix (d : ℕ) := Fin 3 × Fin d

def block (d : ℕ) (T : Table) : Matrix (Ix d) (Ix d) ℝ :=
  Matrix.of fun i j =>
    skew (T i.2 j.2 0) (T i.2 j.2 1) (T i.2 j.2 2) i.1 j.1

def Rep (d r : ℕ) (T : Table) (A B D : Factors) : Prop :=
  ∀ i < d, ∀ j < d, ∀ t < 3, T i j t =
    ∑ l ∈ range r, A i l * B j l * D t l

theorem block_rank {d r : ℕ} {T : Table} {A B D : Factors} (h : Rep d r T A B D) :
    (block d T).rank ≤ 2*r := by
  choose u v huv using fun l : ℕ => wedge (D 0 l) (D 1 l) (D 2 l)
  let L : Matrix (Ix d) (Fin r × Fin 2) ℝ :=
    Matrix.of fun i l => A i.2 l.1 * (if l.2 = 0 then u l.1 i.1 else v l.1 i.1)
  let R : Matrix (Fin r × Fin 2) (Ix d) ℝ :=
    Matrix.of fun l j => B j.2 l.1 * (if l.2 = 0 then v l.1 j.1 else -u l.1 j.1)
  have fac : block d T = L * R := by
    ext ⟨a,i⟩ ⟨b,j⟩
    let f := fun l : ℕ => A i l * B j l
    have key : block d T (a,i) (b,j) =
        ∑ l ∈ range r, f l * skew (D 0 l) (D 1 l) (D 2 l) a b := by
      have ht := h i i.isLt j j.isLt
      fin_cases a <;> fin_cases b <;>
        simp [block, skew, f, ht 0 (by decide), ht 1 (by decide), ht 2 (by decide)]
    rw [key, ← Fin.sum_univ_eq_sum_range, Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl ?_
    intro l _
    rw [huv, Fin.sum_univ_two]
    simp [L, R, f]
    ring
  rw [fac]
  simpa [Nat.mul_comm] using (rank_mul_le_left L R).trans (rank_le_card_width L)

theorem enough {d r : ℕ} {T : Table} {A B D : Factors} (h : Rep d r T A B D)
    (hd : Even d) (hk : 3*d ≤ (block d T).rank + 1) : 3*d ≤ 2*r := by
  have hle := block_rank h
  obtain ⟨m, hm⟩ := hd
  omega

def size (n : ℕ) := 2^(Nat.log 2 (Nat.log 2 n + 1)-1)
def good (n : ℕ) :=
  let P := (Ico 3 n).filter Nat.Prime
  P.filter (fun p => n-p ∈ P)
def freq (n : ℕ) : Table :=
  let d := size n
  fun i j t => (((good n).filter fun p =>
    p/2/d%d = i ∧ p/2%d = j ∧ p/2/d/d%4 = t).card : ℝ)

theorem size_even {n : ℕ} (hn : 65536 ≤ n) : Even (size n) := by
  have h₁ : 16 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) hn
  have h₂ : 4 ≤ Nat.log 2 (Nat.log 2 n + 1) :=
    Nat.le_log_of_pow_le (by decide) (by norm_num; omega)
  unfold size
  exact Even.pow_of_ne_zero (by decide : Even 2) (by omega)

def certificate (n : ℕ) := 3 * size n ≤ (block (size n) (freq n)).rank + 1
def frozen : Prop := by
  classical
  exact
    ∀ n : ℕ, 65536 ≤ n → Even n →
      let P := (Finset.Ico 3 n).filter Nat.Prime
      let k := Nat.log 2 n + 1
      let C := P.filter (fun p => n-p ∈ P)
      let d := 2^(Nat.log 2 k-1)
      let T := fun i j t : ℕ => ((C.filter (fun p =>
        p/2/d%d = i ∧ p/2%d = j ∧ p/2/d/d%4 = t)).card:ℝ)
      ∀ r : ℕ, ∀ A B D : ℕ → ℕ → ℝ,
        (∀ i < d, ∀ j < d, ∀ t < 3,
          T i j t = ∑ l ∈ Finset.range r, A i l*B j l*D t l) →
        3*d ≤ 2*r

theorem sufficient (h : ∀ n, 65536 ≤ n → Even n → certificate n) : frozen := by
  intro n hn he
  dsimp only
  intro r A B D hrep
  exact enough (d := size n) (T := freq n) (A := A) (B := B) (D := D)
    hrep (size_even hn) (h n hn he)

theorem obstruction (hf : ¬ frozen) :
    ∃ n, 65536 ≤ n ∧ Even n ∧ (block (size n) (freq n)).rank + 2 ≤ 3 * size n := by
  by_contra! h
  apply hf
  apply sufficient
  intro n hn he
  unfold certificate
  specialize h n hn he
  omega
end
end GN55
#print axioms GN55.block_rank
#print axioms GN55.sufficient
#print axioms GN55.obstruction

namespace GN55
open Finset
noncomputable section

def Large (d : ℕ) (T : Table) : Prop :=
  ∀ r A B D, Rep d r T A B D → 3*d ≤ 2*r

theorem cost {d : ℕ} {T : Table} (h : Large d T)
    {α : Type} (s : Finset α) (a b c : ℕ → α → ℝ)
    (hr : ∀ i < d, ∀ j < d, ∀ t < 3, T i j t =
      ∑ l ∈ s, a i l * b j l * c t l) : 3*d ≤ 2*s.card := by
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let ext := fun (f : ℕ → α → ℝ) (i l : ℕ) =>
    if hl : l < s.card then f i (e ⟨l,hl⟩).val else 0
  apply h s.card (ext a) (ext b) (ext c)
  intro i hi j hj t ht
  rw [hr i hi j hj t ht, ← Fin.sum_univ_eq_sum_range, ← Finset.sum_coe_sort]
  symm
  apply Fintype.sum_equiv e
  intro l
  simp [ext]

def delta (i j : ℕ) : ℝ := if i = j then 1 else 0

theorem mixed_cover {d : ℕ} {T : Table} (h : Large d T)
    (R C : Finset ℕ) (E : Finset (ℕ × ℕ))
    (hc : ∀ i < d, ∀ j < d, ∀ t < 3, T i j t ≠ 0 →
      i ∈ R ∨ j ∈ C ∨ (i,j) ∈ E) :
    3*d ≤ 2*(R.card*3 + C.card*3 + E.card) := by
  let s := ((R ×ˢ range 3).disjSum (C ×ˢ range 3)).disjSum E
  let a := fun i => Sum.elim
    (Sum.elim (fun p : ℕ × ℕ => delta p.1 i)
      (fun p : ℕ × ℕ => if i ∈ R then 0 else T i p.1 p.2))
    (fun p : ℕ × ℕ => delta p.1 i)
  let b := fun j => Sum.elim
    (Sum.elim (fun p : ℕ × ℕ => T p.1 j p.2)
      (fun p : ℕ × ℕ => delta p.1 j))
    (fun p : ℕ × ℕ => delta p.2 j)
  let c := fun t => Sum.elim
    (Sum.elim (fun p : ℕ × ℕ => delta p.2 t)
      (fun p : ℕ × ℕ => delta p.2 t))
    (fun p : ℕ × ℕ => if p.1 ∈ R ∨ p.2 ∈ C then 0 else T p.1 p.2 t)
  have hs : s.card = R.card*3 + C.card*3 + E.card := by simp [s]
  rw [← hs]
  apply cost h s a b c
  intro i hi j hj t ht
  have er : (∑ p ∈ E, delta p.1 i * delta p.2 j *
      (if p.1 ∈ R ∨ p.2 ∈ C then 0 else T p.1 p.2 t)) =
      if (i,j) ∈ E then (if i ∈ R ∨ j ∈ C then 0 else T i j t) else 0 := by
    rw [← Finset.sum_ite_eq' E (i,j) (fun p : ℕ × ℕ => if p.1 ∈ R ∨ p.2 ∈ C then 0 else T p.1 p.2 t)]
    apply sum_congr rfl
    intro p hp
    by_cases hpi : p = (i,j)
    · subst p; simp [delta]
    simp only [hpi, ↓reduceIte]
    revert hpi
    revert hp
    revert p
    · rintro ⟨x,y⟩ _ hxy
      by_cases hx : x = i
      · have hy : y ≠ j := by grind
        simp [delta, hy]
      · simp [delta, hx]
  simp only [s, a, b, c, sum_disjSum, Sum.elim_inl, Sum.elim_inr, sum_product]
  rw [er]
  simp [delta, mul_ite, ite_mul, ht]
  specialize hc i hi j hj t ht
  split_ifs <;> simp_all

def visible (n : ℕ) := (good n).filter fun p => p/2/size n/size n%4 < 3
def pos (n p : ℕ) := (p/2/size n%size n, p/2%size n)
def cells (n : ℕ) := (visible n).image (pos n)

theorem occupied {n i j t : ℕ} (ht : t < 3) (h : freq n i j t ≠ 0) :
    (i,j) ∈ cells n := by
  simp only [freq, Ne, Nat.cast_eq_zero, card_eq_zero] at h
  obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr h
  obtain ⟨hg, hi, hj, hk⟩ := mem_filter.mp hp
  refine mem_image.mpr ⟨p, mem_filter.mpr ⟨hg, ?_⟩, ?_⟩
  · rw [hk]; exact ht
  · exact Prod.ext hi hj

theorem local_large (hf : frozen) {n : ℕ} (hn : 65536 ≤ n) (he : Even n) :
    Large (size n) (freq n) := hf n hn he

theorem cuts (hf : frozen) {n : ℕ} (hn : 65536 ≤ n) (he : Even n) (R C : Finset ℕ) :
    3 * size n ≤ 2 * (R.card*3 + C.card*3 +
      ((cells n).filter (fun p => p.1 ∉ R ∧ p.2 ∉ C)).card) := by
  apply mixed_cover (local_large hf hn he)
  intro i _ j _ t ht h
  have hij := occupied ht h
  simp only [mem_filter]
  tauto

theorem many_cells (hf : frozen) {n : ℕ} (hn : 65536 ≤ n) (he : Even n) :
    3 * size n ≤ 2 * (cells n).card := by
  simpa using cuts hf hn he ∅ ∅

theorem many_visible (hf : frozen) {n : ℕ} (hn : 65536 ≤ n) (he : Even n) :
    3 * size n ≤ 2 * (visible n).card :=
  (many_cells hf hn he).trans (Nat.mul_le_mul_left _ card_image_le)

theorem many_rows (hf : frozen) {n : ℕ} (hn : 65536 ≤ n) (he : Even n) :
    size n ≤ 2 * ((cells n).image Prod.fst).card := by
  have h := mixed_cover (local_large hf hn he) ((cells n).image Prod.fst) ∅ ∅
    (fun i _ j _ t ht h => Or.inl (mem_image.mpr ⟨(i,j), occupied ht h, rfl⟩))
  simp only [card_empty] at h
  omega

theorem many_cols (hf : frozen) {n : ℕ} (hn : 65536 ≤ n) (he : Even n) :
    size n ≤ 2 * ((cells n).image Prod.snd).card := by
  have h := mixed_cover (local_large hf hn he) ∅ ((cells n).image Prod.snd) ∅
    (fun i _ j _ t ht h => Or.inr (Or.inl (mem_image.mpr ⟨(i,j), occupied ht h, rfl⟩)))
  simp only [card_empty] at h
  omega
end
end GN55
#print axioms GN55.cuts
#print axioms GN55.many_visible
#print axioms GN55.many_rows
#print axioms GN55.many_cols

namespace GN55
open Matrix Finset
noncomputable section

def raw (n i j t : ℕ) : ℤ :=
  let d := size n
  (((good n).filter fun p =>
    p/2/d%d = i ∧ p/2%d = j ∧ p/2/d/d%4 = t).card : ℤ)

def integerBlock (n : ℕ) : Matrix (Ix (size n)) (Ix (size n)) ℤ :=
  Matrix.of fun i j =>
    let x := raw n i.2 j.2 0
    let y := raw n i.2 j.2 1
    let z := raw n i.2 j.2 2
    !![0,z,-y; -z,0,x; y,-x,0] i.1 j.1

theorem realBlock (n : ℕ) :
    (integerBlock n).map (Int.castRingHom ℝ) = block (size n) (freq n) := by
  ext ⟨a,i⟩ ⟨b,j⟩
  fin_cases a <;> fin_cases b <;> simp [integerBlock, block, skew, raw, freq]

theorem modular_minor {n m k : ℕ} (rows cols : Fin k → Ix (size n))
    (hs : 3 * size n ≤ k + 1)
    (hw : (((integerBlock n).map (Int.castRingHom (ZMod m))).submatrix rows cols).det ≠ 0) :
    certificate n := by
  rw [← RingHom.map_det_submatrix] at hw
  have hi : ((integerBlock n).submatrix rows cols).det ≠ 0 := by
    intro hz
    exact hw (by rw [hz, map_zero])
  have hr : ((block (size n) (freq n)).submatrix rows cols).det ≠ 0 := by
    rw [← realBlock, ← RingHom.map_det_submatrix]
    simpa using hi
  have h := Matrix.rank_submatrix_le (block (size n) (freq n)) rows cols
  rw [Matrix.rank_of_det_ne_zero hr, Fintype.card_fin] at h
  exact hs.trans (Nat.add_le_add_right h 1)

def witness (n : ℕ) : Prop :=
  ∃ m k : ℕ, ∃ rows cols : Fin k → Ix (size n),
    3 * size n ≤ k + 1 ∧
    (((integerBlock n).map (Int.castRingHom (ZMod m))).submatrix rows cols).det ≠ 0

theorem from_witness (hw : ∀ n, 65536 ≤ n → Even n → witness n) : frozen := by
  apply sufficient
  intro n hn he
  obtain ⟨_, _, rows, cols, hs, hw'⟩ := hw n hn he
  exact modular_minor rows cols hs hw'

end
end GN55
#print axioms GN55.from_witness

namespace GN55
open Finset
noncomputable section

abbrev Grid (d : ℕ) := Fin d × Fin d × Fin 3
def crop (d : ℕ) (T : Table) : Grid d → ℝ := fun x => T x.1 x.2.1 x.2.2
def atom (a b c : ℕ → ℝ) : Table := fun i j t => a i * b j * c t

theorem drop_rank {d r : ℕ} {T : Table} {A B D : Factors}
    (hr : Rep d r T A B D) (l : ℕ) (hl : l ∈ range r) :
    (block d (T - atom (A · l) (B · l) (D · l))).rank ≤ 2*(r-1) := by
  let s := (range r).erase l
  have hs : s.card = r-1 := by rw [card_erase_of_mem hl, card_range]
  let e := (Fintype.equivFinOfCardEq ((Fintype.card_coe s).trans hs)).symm
  let red := fun (f : Factors) (i k : ℕ) =>
    if hk : k < r-1 then f i (e ⟨k,hk⟩).val else 0
  apply block_rank (A := red A) (B := red B) (D := red D)
  intro i hi j hj t ht
  let f := fun k => A i k * B j k * D t k
  change T i j t - f l = _
  rw [hr i hi j hj t ht, ← sum_erase_add _ f hl, add_sub_cancel_right,
    ← Fin.sum_univ_eq_sum_range, ← sum_coe_sort]
  symm
  apply Fintype.sum_equiv e
  intro k
  simp [f, red]

def reachable (d : ℕ) (T : Table) : Set (Grid d → ℝ) :=
  {w | ∃ a b c : ℕ → ℝ, crop d (atom a b c) = w ∧
     (block d (T - atom a b c)).rank + 4 ≤ 3*d}

theorem obstruction_span {d : ℕ} {T : Table} (hd : Even d) (h : ¬ Large d T) :
    crop d T ∈ Submodule.span ℝ (reachable d T) := by
  unfold Large at h
  push Not at h
  obtain ⟨r,A,B,D,hr,ht⟩ := h
  have hsum : crop d T =
      ∑ l ∈ range r, crop d (atom (A · l) (B · l) (D · l)) := by
    funext x
    simp only [Finset.sum_apply]
    exact hr _ x.1.isLt _ x.2.1.isLt _ x.2.2.isLt
  rw [hsum]
  apply Submodule.sum_mem
  intro l hl
  apply Submodule.subset_span
  refine ⟨(A · l), (B · l), (D · l), rfl, ?_⟩
  have hb := drop_rank hr l hl
  have hl' := mem_range.mp hl
  obtain ⟨u, hu⟩ := hd
  omega

theorem separator {d : ℕ} {T : Table} (hd : Even d)
    (F : (Grid d → ℝ) →ₗ[ℝ] ℝ)
    (hne : F (crop d T) ≠ 0)
    (hs : ∀ a b c : ℕ → ℝ, F (crop d (atom a b c)) ≠ 0 →
      3*d ≤ (block d (T - atom a b c)).rank + 3) : Large d T := by
  by_contra h
  have hsub : Submodule.span ℝ (reachable d T) ≤ LinearMap.ker F := by
    apply Submodule.span_le.mpr
    rintro w ⟨a,b,c,rfl,hr⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    by_contra hne'
    have := hs a b c hne'
    omega
  exact hne (LinearMap.mem_ker.mp (hsub (obstruction_span hd h)))
end
end GN55
#print axioms GN55.obstruction_span
#print axioms GN55.separator

namespace GN55
open Finset Matrix Complex
noncomputable section

def mix (u : Fin 3 → ℂ) (d : ℕ) (T : Table) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j => ∑ t : Fin 3, u t * (T i j t : ℂ)

def component (D : Factors) (u : Fin 3 → ℂ) (l : ℕ) : ℂ :=
  ∑ t : Fin 3, u t * (D t l : ℂ)

theorem mix_entry {d r : ℕ} {T : Table} {A B D : Factors}
    (h : Rep d r T A B D) (u : Fin 3 → ℂ) (i j : Fin d) :
    mix u d T i j = ∑ l : Fin r, (A i l : ℂ) * component D u l * (B j l : ℂ) := by
  simp only [mix, Matrix.of_apply, component, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm (s := univ) (t := univ) (f :=
    fun (l : Fin r) (t : Fin 3) => (A i l : ℂ) * (u t * D t l) * B j l)]
  apply sum_congr rfl
  intro t _
  rw [h i i.isLt j j.isLt t t.isLt, ← Fin.sum_univ_eq_sum_range]
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, mul_sum]
  apply sum_congr rfl
  intro l _
  ring

def realWeights (u : Fin 3 → ℂ) := fun t => ((u t).re : ℂ)

theorem real_component (D : Factors) (u : Fin 3 → ℂ) (l : ℕ) :
    component D (realWeights u) l = ((component D u l).re : ℂ) := by
  simp [component, realWeights, Complex.re_sum]

theorem pencil_rank {d r : ℕ} {T : Table} {A B D : Factors}
    (h : Rep d r T A B D) (u : Fin 3 → ℂ) :
    2 * (mix (realWeights u) d T).rank ≤ (mix u d T).rank + r := by
  let L := fun v => Matrix.of fun (i : Fin d) (l : Fin r) => (A i l : ℂ) * component D v l
  let R := Matrix.of fun (l : Fin r) (j : Fin d) => (B j l : ℂ)
  let S := Matrix.of fun (l : Fin r) (j : Fin d) =>
    (component D (realWeights u) l / component D u l) * (B j l : ℂ)
  have heq (v : Fin 3 → ℂ) : mix v d T = L v * R := by
    ext i j
    exact mix_entry h v i j
  have hreal : mix (realWeights u) d T = L u * S := by
    ext i j
    rw [mix_entry h, Matrix.mul_apply]
    apply sum_congr rfl
    intro l _
    simp only [L, S, Matrix.of_apply, real_component]
    by_cases hz : component D u l = 0
    · simp [hz]
    · field_simp
  have hl : (mix (realWeights u) d T).rank ≤ (L u).rank := by
    rw [hreal]
    exact rank_mul_le_left _ _
  have hr : (mix (realWeights u) d T).rank ≤ R.rank := by
    rw [heq]
    exact rank_mul_le_right _ _
  rw [heq u, two_mul]
  simpa only [Fintype.card_fin] using (Nat.add_le_add hl hr).trans (Matrix.rank_mul_ge (L u) R)

theorem pencil_large {d : ℕ} {T : Table} (u : Fin 3 → ℂ)
    (h : 3*d + 2*(mix u d T).rank ≤ 4*(mix (realWeights u) d T).rank) :
    Large d T := by
  intro r A B D hrep
  have := pencil_rank hrep u
  omega
end
end GN55
#print axioms GN55.pencil_large

namespace GN55
open Matrix Complex
noncomputable section

-- An abstract positive table, not an arithmetic counterexample.
def demo : Table := fun i j t =>
  if t = 1 then (if i = 0 then (if j = 0 then 4 else 2) else 5)
  else (if i = 0 ∨ j = 0 then 1 else 2)

def coeff : Fin 3 → ℂ := ![1-3*I, I, 0]

theorem demo_large : Large 2 demo := by
  have hx : mix (realWeights coeff) 2 demo = !![1,1;1,2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [mix, Fin.sum_univ_succ, realWeights, coeff, demo]
  have hd : (mix (realWeights coeff) 2 demo).det ≠ 0 := by
    rw [hx, det_fin_two]
    norm_num
  have hz : mix coeff 2 demo = vecMulVec ![1+I,1+2*I] ![1,-I] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      apply Complex.ext <;>
      norm_num [mix, Fin.sum_univ_succ, coeff, demo, vecMulVec]
  apply pencil_large coeff
  rw [rank_of_det_ne_zero hd, Fintype.card_fin, hz]
  have h := Matrix.rank_vecMulVec_le (![1+I,1+2*I] : Fin 2 → ℂ) ![1,-I]
  omega

theorem demo_corank : (block 2 demo).rank ≤ 4 := by
  let L : Matrix (Ix 2) (Fin 4) ℝ := Matrix.of fun x =>
    (![![-6,2,-1,0], ![-5,0,0,-1], ![1,0,0,0], ![0,1,0,0], ![0,0,1,0], ![0,0,0,1]]
      : Fin 6 → Fin 4 → ℝ) ⟨2*x.1.val+x.2.val, by omega⟩
  let R : Matrix (Fin 4) (Ix 2) ℝ := Matrix.of fun i x =>
    (!![-1,-1,0,0,1,1; -1,-2,0,0,1,2; 4,2,-1,-1,0,0; 5,5,-1,-2,0,0]
      : Matrix (Fin 4) (Fin 6) ℝ) i ⟨2*x.1.val+x.2.val, by omega⟩
  have hf : block 2 demo = L * R := by
    ext ⟨a,i⟩ ⟨b,j⟩
    fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
      norm_num [block, skew, demo, L, R, Matrix.mul_apply, Fin.sum_univ_succ]
  rw [hf]
  simpa using (rank_mul_le_left L R).trans (rank_le_card_width L)
end
end GN55
#print axioms GN55.demo_large
#print axioms GN55.demo_corank

namespace GN55
noncomputable section

def tests (n : ℕ) : Prop :=
  witness n ∨
  (∃ u : Fin 3 → ℂ, 3*size n + 2*(mix u (size n) (freq n)).rank ≤
    4*(mix (realWeights u) (size n) (freq n)).rank) ∨
  crop (size n) (freq n) ∉ Submodule.span ℝ (reachable (size n) (freq n))

theorem pointwise {n : ℕ} (hn : 65536 ≤ n) (h : tests n) :
    Large (size n) (freq n) := by
  rcases h with ⟨_,_,rows,cols,hs,hw⟩ | ⟨u,hu⟩ | hsep
  · intro r A B D hr
    exact enough hr (size_even hn) (modular_minor rows cols hs hw)
  · exact pencil_large u hu
  · by_contra hf
    exact hsep (obstruction_span (size_even hn) hf)

theorem remaining_iff : frozen ↔
    ∀ n, 65536 ≤ n → Even n → ¬ tests n → Large (size n) (freq n) := by
  constructor
  · intro hf n hn he _
    exact local_large hf hn he
  · intro h n hn he
    by_cases hw : tests n
    · exact pointwise hn hw
    · exact h n hn he hw

theorem all_tests_suffice (h : ∀ n, 65536 ≤ n → Even n → tests n) : frozen :=
  remaining_iff.mpr (fun n hn he hw => (hw (h n hn he)).elim)
end
end GN55
#print axioms GN55.pointwise
#print axioms GN55.remaining_iff
#print axioms GN55.all_tests_suffice

namespace GN55
open Matrix Module
noncomputable section

theorem maximalMinor {K ι κ : Type} [Field K] [Fintype ι] [Fintype κ] (M : Matrix ι κ K) :
    ∃ (r : Fin M.rank → ι) (c : Fin M.rank → κ), (M.submatrix r c).det ≠ 0 := by
  classical
  obtain ⟨α,f,hf,hspan,hind⟩ := exists_linearIndependent' K M.col
  let := Fintype.ofInjective f hf
  have hα : Fintype.card α = M.rank := by
    rw [← finrank_span_eq_card hind, hspan, M.rank_eq_finrank_span_cols]
  let e := (Fintype.equivFinOfCardEq hα).symm
  let c := f ∘ e
  let N := M.submatrix id c
  have hc : LinearIndependent K N.col := hind.comp e e.injective
  have hr : N.rank = M.rank := by
    rw [N.rank_eq_finrank_span_cols, finrank_span_eq_card hc, Fintype.card_fin]
  obtain ⟨β,g,hg,hspan',hind'⟩ := exists_linearIndependent' K N.row
  let := Fintype.ofInjective g hg
  have hβ : Fintype.card β = M.rank := by
    rw [← finrank_span_eq_card hind', hspan', ← N.rank_eq_finrank_span_row, hr]
  let e' := (Fintype.equivFinOfCardEq hβ).symm
  let r := g ∘ e'
  have hl : LinearIndependent K (M.submatrix r c).row := hind'.comp e' e'.injective
  exact ⟨r,c, Matrix.nonsingular_iff_det_ne_zero.mp (Matrix.linearIndependent_row_iff.mp hl)⟩

theorem exists_modulus {z : ℤ} (hz : z ≠ 0) :
    ∃ m : ℕ, 1 < m ∧ (z : ZMod m) ≠ 0 := by
  refine ⟨z.natAbs+2, by omega, ?_⟩
  intro h
  have hh := Int.natAbs_le_of_dvd_ne_zero ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h) hz
  rw [Int.natAbs_natCast] at hh
  omega

theorem noWitness {n : ℕ} (h : ¬ witness n) (K : Type) [Field K] :
    ((integerBlock n).map (Int.castRingHom K)).rank + 2 ≤ 3 * size n := by
  let M := (integerBlock n).map (Int.castRingHom K)
  by_contra! hb
  obtain ⟨r,c,hdet⟩ := maximalMinor M
  have hz : ((integerBlock n).submatrix r c).det ≠ 0 := by
    unfold M at hdet
    rw [← RingHom.map_det_submatrix] at hdet
    intro he
    exact hdet (by rw [he,map_zero])
  obtain ⟨m,_,hm⟩ := exists_modulus hz
  apply h
  refine ⟨m, M.rank, r, c, ?_, ?_⟩
  · change M.rank + 2 > 3 * size n at hb
    omega
  · rw [← RingHom.map_det_submatrix]
    exact hm

theorem witness_iff (n : ℕ) : witness n ↔ certificate n := by
  constructor
  · rintro ⟨_,_,r,c,hs,hw⟩
    exact modular_minor r c hs hw
  · intro h
    by_contra hn
    have hx := noWitness hn ℝ
    rw [realBlock] at hx
    unfold certificate at h
    omega

end
end GN55
#print axioms GN55.maximalMinor
#print axioms GN55.noWitness
#print axioms GN55.witness_iff

namespace GN55
open Matrix Module
noncomputable section
variable {K ι : Type} [Field K] [Fintype ι]

theorem pin (M : Matrix ι ι K) (h : M.rank + 2 ≤ Fintype.card ι)
    (f : (ι → K) →ₗ[K] K) :
    ∃ x : ι → K, M *ᵥ x = 0 ∧ f x = 0 ∧ x ≠ 0 := by
  let S := LinearMap.ker M.mulVecLin
  have hs : 2 ≤ finrank K S := by
    have hr := M.mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_pi] at hr
    change M.rank + finrank K S = _ at hr
    omega
  let g := f.comp S.subtype
  have hg : LinearMap.ker g ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by rw [Module.finrank_self]; exact hs)
  obtain ⟨x,hx,hne⟩ := (LinearMap.ker g).ne_bot_iff.mp hg
  refine ⟨x.val, LinearMap.mem_ker.mp x.property, LinearMap.mem_ker.mp hx, ?_⟩
  exact fun he => hne (Subtype.ext he)

def frame (M : Matrix ι ι K) : Prop :=
  ∃ (a b : ι) (x y : ι → K),
    M *ᵥ x = 0 ∧ M *ᵥ y = 0 ∧
    x a = 1 ∧ x b = 0 ∧ y a = 0 ∧ y b = 1

theorem kernel_frame (M : Matrix ι ι K) (h : M.rank + 2 ≤ Fintype.card ι) : frame M := by
  obtain ⟨u,hu,_,hne⟩ := pin M h 0
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hne
  change u a ≠ 0 at ha
  obtain ⟨v,hv,hva,hne'⟩ := pin M h (LinearMap.proj a)
  change v a = 0 at hva
  obtain ⟨b,hb⟩ := Function.ne_iff.mp hne'
  change v b ≠ 0 at hb
  let y := (v b)⁻¹ • v
  have hya : y a = 0 := by simp [y, hva]
  have hyb : y b = 1 := by simp [y, hb]
  have hy : M *ᵥ y = 0 := by simp [y, Matrix.mulVec_smul, hv]
  refine ⟨a,b,(u a)⁻¹ • (u - u b • y),y,?_,hy,?_,?_,hya,hyb⟩
  · rw [mulVec_smul, mulVec_sub, mulVec_smul, hu, hy, smul_zero, sub_zero, smul_zero]
  · simp [hya,ha]
  · simp [hyb]

theorem two_sided {n : ℕ} (hw : ¬ witness n) (K : Type) [Field K] :
    let M := (integerBlock n).map (Int.castRingHom K)
    frame M ∧ frame Mᵀ := by
  intro M
  have hr : M.rank + 2 ≤ Fintype.card (Ix (size n)) := by
    simpa [Ix, M] using noWitness hw K
  exact ⟨kernel_frame M hr, kernel_frame Mᵀ (by rw [rank_transpose]; exact hr)⟩
end
end GN55
#print axioms GN55.pin
#print axioms GN55.two_sided

namespace GN55
open Matrix Finset
noncomputable section
variable {K : Type} [Field K]
def counts (n : ℕ) (rev : Bool) (i j : Fin (size n)) (t : Fin 3) : ℤ :=
  if rev then raw n j i t else raw n i j t

def Balance (n : ℕ) (rev : Bool) (x : Ix (size n) → K) : Prop :=
  ∀ (i : Fin (size n)) (a b : Fin 3),
    ∑ j, (counts n rev i j a : K) * x (b,j) =
    ∑ j, (counts n rev i j b : K) * x (a,j)

def side (n : ℕ) (K : Type) [Field K] (rev : Bool) :=
  let M := (integerBlock n).map (Int.castRingHom K)
  if rev then -Mᵀ else M

theorem balance_iff {n : ℕ} (rev : Bool) (x : Ix (size n) → K) :
    side n K rev *ᵥ x = 0 ↔ Balance n rev x := by
  have key (i : Fin (size n)) (a : Fin 3) :
      (side n K rev *ᵥ x) (a,i) =
      (∑ j, (counts n rev i j (a+2) : K) * x (a+1,j)) -
      (∑ j, (counts n rev i j (a+1) : K) * x (a+2,j)) := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_succ]
    cases rev <;> fin_cases a <;>
      simp [side, integerBlock, counts, Fin.sum_univ_succ] <;> ring
  constructor
  · intro h i a b
    have hh (c : Fin 3) := (sub_eq_zero.mp ((key i c).symm.trans (by rw [h]; rfl)))
    fin_cases a <;> fin_cases b <;> first
      | rfl
      | exact hh 0
      | exact hh 1
      | exact hh 2
      | exact (hh 0).symm
      | exact (hh 1).symm
      | exact (hh 2).symm
  · intro h
    funext ⟨a,i⟩
    rw [key, h i, sub_self]
    rfl

def rowBin (n p : ℕ) : Fin (size n) := ⟨p/2/size n%size n,
  Nat.mod_lt _ (by unfold size; positivity)⟩
def colBin (n p : ℕ) : Fin (size n) := ⟨p/2%size n,
  Nat.mod_lt _ (by unfold size; positivity)⟩
def bin (n : ℕ) (rev : Bool) (p : ℕ) := if rev then colBin n p else rowBin n p
def layer (n p : ℕ) := p/2/size n/size n%4

theorem counts_eq (n : ℕ) (rev : Bool) (i j : Fin (size n)) (t : Fin 3) :
    counts n rev i j t = (((good n).filter fun p =>
      bin n rev p = i ∧ bin n (!rev) p = j ∧ layer n p = t).card : ℤ) := by
  cases rev <;> simp [counts, raw, bin, colBin, rowBin, layer, Fin.ext_iff, and_left_comm]

def moment (n : ℕ) (rev : Bool) (x : Ix (size n) → K)
    (i : Fin (size n)) (a b : Fin 3) : K :=
  ∑ p ∈ (good n).filter (fun p => bin n rev p = i ∧ layer n p = a),
      x (b,bin n (!rev) p)

theorem counts_moment {n : ℕ} (rev : Bool) (x : Ix (size n) → K)
    (i : Fin (size n)) (a b : Fin 3) :
    (∑ j, (counts n rev i j a : K) * x (b,j)) = moment n rev x i a b := by
  have entry (j : Fin (size n)) : (counts n rev i j a : K) * x (b,j) =
      ∑ p ∈ good n, if bin n rev p = i ∧ bin n (!rev) p = j ∧ layer n p = a
        then x (b,j) else 0 := by
    rw [counts_eq, ← Finset.sum_filter, sum_const, nsmul_eq_mul, Int.cast_natCast]
  simp_rw [entry]
  rw [Finset.sum_comm, moment, sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  rw [sum_eq_single (bin n (!rev) p)]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

def PrimeBalance (n : ℕ) (rev : Bool) (x : Ix (size n) → K) : Prop :=
  ∀ i a b, moment n rev x i a b = moment n rev x i b a

theorem prime_balance_iff {n : ℕ} (rev : Bool) (x : Ix (size n) → K) :
    side n K rev *ᵥ x = 0 ↔ PrimeBalance n rev x := by
  simp only [balance_iff, Balance, counts_moment, PrimeBalance]

theorem two_prime_balances {n : ℕ} (hw : ¬ witness n) (rev : Bool) (K : Type) [Field K] :
    ∃ (a b : Ix (size n)) (x y : Ix (size n) → K),
    PrimeBalance n rev x ∧ PrimeBalance n rev y ∧
    x a = 1 ∧ x b = 0 ∧ y a = 0 ∧ y b = 1 := by
  have h := two_sided hw K
  have hf : frame (side n K rev) := by
    cases rev
    · exact h.1
    · obtain ⟨a,b,x,y,hx,hy,hxy⟩ := h.2
      exact ⟨a,b,x,y,by simp only [side, ↓reduceIte, neg_mulVec,hx,neg_zero],by simp only [side, ↓reduceIte, neg_mulVec,hy,neg_zero],hxy⟩
  obtain ⟨a,b,x,y,hx,hy,hxy⟩ := hf
  exact ⟨a,b,x,y,(prime_balance_iff rev x).mp hx,(prime_balance_iff rev y).mp hy,hxy⟩
end
end GN55
#print axioms GN55.two_prime_balances

namespace GN55
open Matrix
open scoped nonZeroDivisors
noncomputable section
variable {ι : Type} [Fintype ι]

theorem clear_kernel (M : Matrix ι ι ℤ) (x : ι → ℚ)
    (h : (M.map (Int.castRingHom ℚ)) *ᵥ x = 0) (hx : x ≠ 0) :
    ∃ v : ι → ℤ, M *ᵥ v = 0 ∧ v ≠ 0 ∧ ∀ a, x a = 0 → v a = 0 := by
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite (ℤ⁰) x
  choose v hv using hd
  have hd0 : (d.val : ℚ) ≠ 0 := by
    exact_mod_cast (nonZeroDivisors.ne_zero d.property)
  have eqv (i : ι) : (v i : ℚ) = (d.val : ℚ) * x i := by
    simpa [zsmul_eq_mul] using hv i
  refine ⟨v,?_,?_,?_⟩
  · have hs : (Int.castRingHom ℚ) ∘ v = (d.val : ℚ) • x := funext eqv
    funext i
    have hi := RingHom.map_mulVec (Int.castRingHom ℚ) M v i
    rw [hs, mulVec_smul, h, smul_zero] at hi
    exact_mod_cast (show ((M *ᵥ v) i : ℚ) = 0 from hi)
  · intro hv0
    apply hx
    funext i
    have hi := eqv i
    rw [hv0, Pi.zero_apply, Int.cast_zero] at hi
    exact (mul_eq_zero.mp hi.symm).resolve_left hd0
  · intro i hi
    have hh := eqv i
    rw [hi, mul_zero] at hh
    exact_mod_cast hh

theorem primitive_kernel (M : Matrix ι ι ℤ) (v : ι → ℤ)
    (h : M *ᵥ v = 0) (k : ι) (hk : v k ≠ 0) :
    ∃ w : ι → ℤ, M *ᵥ w = 0 ∧ (∃ b, ¬ 2 ∣ w b) ∧ ∀ a, v a = 0 → w a = 0 := by
  by_cases hodd : ∃ b, ¬ 2 ∣ v b
  · exact ⟨v,h,hodd,fun _ ha => ha⟩
  push Not at hodd
  choose u hu using hodd
  have he : v = (2 : ℤ) • u := funext hu
  have hz : M *ᵥ u = 0 := by
    rw [he,mulVec_smul] at h
    funext i
    have hi := congrFun h i
    simp only [Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hi ⊢
    omega
  have hk' : u k ≠ 0 := by have := hu k; omega
  obtain ⟨w,hw,ho,hs⟩ := primitive_kernel M u hz k hk'
  exact ⟨w,hw,ho,fun a ha => hs a (by have := hu a; omega)⟩
termination_by (v k).natAbs
decreasing_by
  have := hu k
  omega

theorem primitive_pin (M : Matrix ι ι ℤ)
    (h : (M.map (Int.castRingHom ℚ)).rank + 2 ≤ Fintype.card ι) (a : ι) :
    ∃ w : ι → ℤ, M *ᵥ w = 0 ∧ w a = 0 ∧ ∃ b, ¬ 2 ∣ w b := by
  obtain ⟨x,hx,ha,hne⟩ := pin _ h (LinearMap.proj a)
  obtain ⟨v,hv,hvne,hs⟩ := clear_kernel M x hx hne
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hvne
  obtain ⟨w,hw,ho,hz⟩ := primitive_kernel M v hv k hk
  exact ⟨w,hw,hz a (hs a ha),ho⟩

end
end GN55
#print axioms GN55.primitive_pin

namespace GN55
open Matrix
noncomputable section
variable {ι : Type} [Fintype ι]

def bit (v : ι → ℤ) : ι → ℤ := fun i => v i % 2
def modKernel (M : Matrix ι ι ℤ) (x : ι → ℤ) : Prop :=
  ∀ i, 2 ∣ (M *ᵥ x) i

def lifts (M : Matrix ι ι ℤ) (x : ι → ℤ) : Prop :=
  modKernel M x ∧ ∀ y, modKernel Mᵀ y → 4 ∣ (y ⬝ᵥ (M *ᵥ x))

theorem bit_lifts (M : Matrix ι ι ℤ) {v : ι → ℤ} (h : M *ᵥ v = 0) :
    lifts M (bit v) := by
  let u := fun i => -(v i / 2)
  have hbit : bit v = v + (2 : ℤ) • u := by
    funext i
    simp only [bit, u, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    omega
  have he : M *ᵥ bit v = (2 : ℤ) • (M *ᵥ u) := by
    rw [hbit, mulVec_add, h, zero_add, mulVec_smul]
  constructor
  · intro i
    rw [he]
    exact ⟨(M *ᵥ u) i,rfl⟩
  · intro y hy
    unfold modKernel at hy
    choose z hz using hy
    have hzy : y ᵥ* M = (2 : ℤ) • z := by
      rw [← mulVec_transpose]
      exact funext hz
    rw [he, dotProduct_smul, dotProduct_mulVec, hzy, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    exact ⟨z ⬝ᵥ u, by ring⟩

def bitTest (M : Matrix ι ι ℤ) (a : ι) : Prop :=
  ∃ x : ι → ℤ, (∀ i, x i = 0 ∨ x i = 1) ∧ x a = 0 ∧ (∃ b, x b = 1) ∧ lifts M x

theorem lift_pinned (M : Matrix ι ι ℤ)
    (h : (M.map (Int.castRingHom ℚ)).rank + 2 ≤ Fintype.card ι) (a : ι) :
    bitTest M a := by
  obtain ⟨v,hv,ha,b,hb⟩ := primitive_pin M h a
  refine ⟨bit v,?_,by simp [bit,ha],⟨b,?_⟩,bit_lifts M hv⟩
  · intro i; unfold bit; omega
  · unfold bit; omega

theorem arithmetic_lift {n : ℕ} (h : ¬ witness n) (a : Ix (size n)) :
    bitTest (integerBlock n) a ∧ bitTest (integerBlock n)ᵀ a := by
  have hr : ((integerBlock n).map (Int.castRingHom ℚ)).rank + 2 ≤ Fintype.card (Ix (size n)) :=
    by simpa [Ix] using noWitness h ℚ
  refine ⟨lift_pinned _ hr a, lift_pinned _ ?_ a⟩
  rw [Matrix.transpose_map, rank_transpose]
  exact hr

theorem certify_lift {n : ℕ} (hn : 65536 ≤ n) (a : Ix (size n))
    (h : ¬ (bitTest (integerBlock n) a ∧ bitTest (integerBlock n)ᵀ a)) :
    Large (size n) (freq n) := by
  have hw : witness n := by
    by_contra hnw
    exact h (arithmetic_lift hnw a)
  intro r A B D hr
  exact enough hr (size_even hn) ((witness_iff n).mp hw)
end
end GN55
#print axioms GN55.arithmetic_lift
#print axioms GN55.certify_lift

namespace GN55
open Matrix Module Finset
noncomputable section

theorem nullity_of_pins {ι : Type} [Fintype ι] [Nonempty ι] (M : Matrix ι ι ℝ)
    (h : ∀ a, ∃ v : ι → ℝ, M *ᵥ v = 0 ∧ v a = 0 ∧ v ≠ 0) :
    M.rank + 2 ≤ Fintype.card ι := by
  let S := LinearMap.ker M.mulVecLin
  have hs : 2 ≤ finrank ℝ S := by
    by_contra! hle
    obtain ⟨v,hv⟩ := finrank_le_one_iff.mp (show finrank ℝ S ≤ 1 by omega)
    obtain ⟨a,ha⟩ : ∃ a, v.val a ≠ 0 := by
      by_contra! hz
      obtain ⟨w,hw,_,hn⟩ := h (Classical.arbitrary ι)
      obtain ⟨c,hc⟩ := hv ⟨w, LinearMap.mem_ker.mpr hw⟩
      apply hn
      have eq : c • v.val = w := congrArg Subtype.val hc
      rw [← eq, show v.val = 0 from funext hz, smul_zero]
    obtain ⟨w,hw,hwa,hn⟩ := h a
    obtain ⟨c,hc⟩ := hv ⟨w, LinearMap.mem_ker.mpr hw⟩
    have eq : c • v.val = w := congrArg Subtype.val hc
    have hc0 : c = 0 := (mul_eq_zero.mp ((congrFun eq a).trans hwa)).resolve_right ha
    exact hn (by rw [← eq, hc0, zero_smul])
  have hr := M.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at hr
  change M.rank + finrank ℝ S = _ at hr
  omega

def intMoment (n : ℕ) (x : Ix (size n) → ℤ)
    (i : Fin (size n)) (a b : Fin 3) : ℤ :=
  ∑ p ∈ (good n).filter (fun p => rowBin n p = i ∧ layer n p = a), x (b,colBin n p)

def integerRelations (n : ℕ) : Prop :=
  ∀ k : Ix (size n), ∃ x : Ix (size n) → ℤ,
    x k = 0 ∧ (∃ j, ¬ 2 ∣ x j) ∧ ∀ i a b, intMoment n x i a b = intMoment n x i b a

theorem intRelation_iff {n : ℕ} (x : Ix (size n) → ℤ) :
    (∀ i a b, intMoment n x i a b = intMoment n x i b a) ↔
      integerBlock n *ᵥ x = 0 := by
  let y := (Int.castRingHom ℝ) ∘ x
  have eq (i : Fin (size n)) (a b : Fin 3) :
      moment n false y i a b = (intMoment n x i a b : ℝ) := by
    simp [moment, intMoment, bin, y]
  have h : PrimeBalance n false y ↔ integerBlock n *ᵥ x = 0 := by
    rw [← prime_balance_iff]
    change ((integerBlock n).map (Int.castRingHom ℝ)) *ᵥ ((Int.castRingHom ℝ) ∘ x) = 0 ↔ _
    rw [funext_iff, funext_iff]
    apply forall_congr'
    intro i
    rw [← RingHom.map_mulVec]
    simp
  rw [← h]
  simp only [PrimeBalance, eq, Int.cast_inj]

theorem arithmetic_iff (n : ℕ) : ¬ witness n ↔ integerRelations n := by
  constructor
  · intro h k
    have hr : ((integerBlock n).map (Int.castRingHom ℚ)).rank + 2 ≤ Fintype.card (Ix (size n)) :=
      by simpa [Ix] using noWitness h ℚ
    obtain ⟨v,hv,hk,ho⟩ := primitive_pin _ hr k
    exact ⟨v,hk,ho,(intRelation_iff v).mpr hv⟩
  · intro h hw
    have hd : 0 < size n := by unfold size; positivity
    let : Nonempty (Ix (size n)) := ⟨(0,⟨0,hd⟩)⟩
    have hh : (block (size n) (freq n)).rank + 2 ≤ Fintype.card (Ix (size n)) := by
      rw [← realBlock]
      apply nullity_of_pins
      intro k
      obtain ⟨v,hvk,⟨j,hj⟩,hrel⟩ := h k
      refine ⟨(Int.castRingHom ℝ) ∘ v,?_,by simp [hvk],?_⟩
      · funext i
        rw [← RingHom.map_mulVec, (intRelation_iff v).mp hrel]
        simp
      · intro hz
        have h0 : v j = 0 := by simpa using congrFun hz j
        exact hj (by rw [h0]; exact dvd_zero _)
    simp only [Ix, Fintype.card_prod, Fintype.card_fin] at hh
    have hy := (witness_iff n).mp hw
    unfold certificate at hy
    omega
end
end GN55
#print axioms GN55.arithmetic_iff

namespace GN55
open Matrix Module Finset
noncomputable section

theorem saturated {ι : Type} [Fintype ι] {M P Q : Matrix ι ι ℝ}
    (hs : M = P + Q) (h : P.rank + Q.rank ≤ M.rank) :
    P.rank + Q.rank = M.rank ∧ ∀ x, M *ᵥ x = 0 → P *ᵥ x = 0 := by
  let U := LinearMap.range P.mulVecLin
  let V := LinearMap.range Q.mulVecLin
  have hle : LinearMap.range M.mulVecLin ≤ U ⊔ V := by
    rintro _ ⟨x,rfl⟩
    refine Submodule.mem_sup.mpr ⟨_,⟨x,rfl⟩,_,⟨x,rfl⟩,?_⟩
    simp [hs]
  have hm : M.rank ≤ finrank ℝ ↥(U ⊔ V) := Submodule.finrank_mono hle
  have hc : finrank ℝ ↥(U ⊔ V) + finrank ℝ ↥(U ⊓ V) = P.rank + Q.rank :=
    Submodule.finrank_sup_add_finrank_inf_eq U V
  have hz : U ⊓ V = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  refine ⟨by omega, ?_⟩
  intro x hx
  rw [hs, add_mulVec] at hx
  have hp : P *ᵥ x ∈ U ⊓ V := by
    refine ⟨⟨x,rfl⟩,⟨-x,?_⟩⟩
    rw [mulVecLin_apply, mulVec_neg, ← eq_neg_of_add_eq_zero_left hx]
  rwa [hz,Submodule.mem_bot] at hp

theorem block_sub (d : ℕ) (T U : Table) :
    block d T = block d U + block d (T - U) := by
  ext ⟨a,i⟩ ⟨b,j⟩
  fin_cases a <;> fin_cases b <;> simp [block,skew] <;> ring

theorem atom_bound (d : ℕ) (a b c : ℕ → ℝ) : (block d (atom a b c)).rank ≤ 2 := by
  apply block_rank (r := 1) (A := fun i _ => a i) (B := fun j _ => b j) (D := fun t _ => c t)
  intro i _ j _ t _
  simp [atom]

def compatible (d : ℕ) (T U : Table) : Prop :=
  (block d U).rank = 2 ∧
  (∀ x, block d T *ᵥ x = 0 → block d U *ᵥ x = 0) ∧
  (∀ y, (block d T)ᵀ *ᵥ y = 0 → (block d U)ᵀ *ᵥ y = 0)

theorem forced_atom {d : ℕ} {T : Table} (h : (block d T).rank + 2 = 3*d)
    {a b c : ℕ → ℝ} (hr : (block d (T - atom a b c)).rank + 4 ≤ 3*d) :
    compatible d T (atom a b c) := by
  have hp := atom_bound d a b c
  have hs := block_sub d T (atom a b c)
  have hh := saturated hs (by omega)
  have ht := congrArg Matrix.transpose hs
  rw [transpose_add] at ht
  have hh' := saturated ht (by rw [rank_transpose, rank_transpose, rank_transpose]; omega)
  exact ⟨by omega,hh.2,hh'.2⟩

theorem forced_summands {d r : ℕ} {T : Table} {A B D : Factors} (hr : Rep d r T A B D)
    (h : (block d T).rank + 2 = 3*d) (hd : Even d) (hl : 2*r < 3*d) :
    2*r = 3*d - 2 ∧ ∀ l ∈ range r, compatible d T (atom (A · l) (B · l) (D · l)) := by
  have hh := block_rank hr
  obtain ⟨m,hm⟩ := hd
  refine ⟨by omega,?_⟩
  intro l hmem
  apply forced_atom h
  have hpos := mem_range.mp hmem
  have := drop_rank hr l hmem
  omega
end
end GN55
#print axioms GN55.forced_atom
#print axioms GN55.forced_summands

namespace GN55
open Matrix Finset
noncomputable section

def proj3 {d : ℕ} (b : ℕ → ℝ) (x : Ix d → ℝ) (t : Fin 3) :=
  ∑ j : Fin d, b j * x (t,j)

def aligned (c : ℕ → ℝ) (z : Fin 3 → ℝ) : Prop :=
  ∀ t u : Fin 3, c t * z u = c u * z t

theorem atom_direction {d : ℕ} {a b c : ℕ → ℝ}
    (hr : (block d (atom a b c)).rank = 2) {x : Ix d → ℝ}
    (hx : block d (atom a b c) *ᵥ x = 0) : aligned c (proj3 b x) := by
  obtain ⟨i,hi⟩ : ∃ i : Fin d, a i ≠ 0 := by
    by_contra! hz
    have h0 : block d (atom a b c) = 0 := by
      ext ⟨u,i⟩ ⟨v,j⟩
      fin_cases u <;> fin_cases v <;> simp [block,skew,atom,hz]
    rw [h0,rank_zero] at hr
    omega
  have e (t : Fin 3) : c (t+2 : Fin 3) * proj3 b x (t+1) =
      c (t+1 : Fin 3) * proj3 b x (t+2) := by
    have ht := congrFun hx (t,i)
    have he : (block d (atom a b c) *ᵥ x) (t,i) =
        a i * (c (t+2 : Fin 3) * proj3 b x (t+1) - c (t+1 : Fin 3) * proj3 b x (t+2)) := by
      simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,proj3,Fin.sum_univ_succ]
      fin_cases t <;> simp [block, skew, atom, mul_sub, mul_sum]
      all_goals
        simp only [← sum_neg_distrib, ← sum_add_distrib, ← sum_sub_distrib]
        apply sum_congr rfl
        intro j _
        ring
    rw [he,Pi.zero_apply] at ht
    exact sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left hi)
  intro t u
  fin_cases t <;> fin_cases u <;> first
    | rfl
    | exact e 0
    | exact e 1
    | exact e 2
    | exact (e 0).symm
    | exact (e 1).symm
    | exact (e 2).symm

theorem atom_transpose (d : ℕ) (a b c : ℕ → ℝ) :
    (block d (atom a b c))ᵀ = -block d (atom b a c) := by
  ext ⟨u,i⟩ ⟨v,j⟩
  fin_cases u <;> fin_cases v <;> simp [block,skew,atom,mul_comm]

theorem both_directions {d : ℕ} {a b c : ℕ → ℝ} {T : Table}
    (h : compatible d T (atom a b c)) :
    (∀ x, block d T *ᵥ x = 0 → aligned c (proj3 b x)) ∧
    (∀ y, (block d T)ᵀ *ᵥ y = 0 → aligned c (proj3 a y)) := by
  refine ⟨fun _ hx => atom_direction h.1 (h.2.1 _ hx),?_⟩
  intro y hy
  have hr := h.1
  rw [← rank_transpose, atom_transpose] at hr
  have hz := h.2.2 y hy
  rw [atom_transpose, neg_mulVec, neg_eq_zero] at hz
  apply atom_direction (a := b) _ hz
  have he : (-block d (atom b a c)).rank = (block d (atom b a c)).rank := by
    rw [← neg_one_smul ℝ (block d (atom b a c))]
    exact rank_smul_of_mem_nonZeroDivisors _ (by simp)
  exact he.symm.trans hr

end
end GN55
#print axioms GN55.both_directions

namespace GN55
open Finset Matrix
noncomputable section

def part (A B D : Factors) (s : Finset ℕ) : Table :=
  fun i j t => ∑ l ∈ s, A i l * B j l * D t l

theorem part_bound {d : ℕ} (A B D : Factors) (s : Finset ℕ) :
    (block d (part A B D s)).rank ≤ 2*s.card := by
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let red := fun (f : Factors) (i k : ℕ) =>
    if hk : k < s.card then f i (e ⟨k,hk⟩).val else 0
  apply block_rank (A := red A) (B := red B) (D := red D)
  intro i _ j _ t _
  rw [part, ← Fin.sum_univ_eq_sum_range, ← sum_coe_sort]
  symm
  apply Fintype.sum_equiv e
  intro k
  simp [red]

theorem split_rank {d r : ℕ} {T : Table} {A B D : Factors} (hr : Rep d r T A B D)
    {s : Finset ℕ} (hs : s ⊆ range r) :
    (block d (T - part A B D s)).rank ≤ 2*(r-s.card) := by
  have eq : block d (T - part A B D s) = block d (part A B D (range r \ s)) := by
    have he (i j : Fin d) (t : ℕ) (ht : t < 3) :
        (T - part A B D s) i j t = part A B D (range r \ s) i j t := by
      rw [Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,part,part,hr _ i.isLt _ j.isLt _ ht]
      exact (eq_sub_of_add_eq (sum_sdiff hs)).symm
    ext ⟨a,i⟩ ⟨b,j⟩
    simp only [block, Matrix.of_apply, he i j 0 (by decide), he i j 1 (by decide),
      he i j 2 (by decide)]
  rw [eq]
  simpa [card_sdiff_of_subset hs] using part_bound (d := d) A B D (range r \ s)

theorem every_subset {d r : ℕ} {T : Table} {A B D : Factors} (hr : Rep d r T A B D)
    (h : (block d T).rank + 2 = 3*d) (hd : Even d) (hl : 2*r < 3*d)
    {s : Finset ℕ} (hs : s ⊆ range r) :
    (block d (part A B D s)).rank = 2*s.card ∧
    (block d (T - part A B D s)).rank = 2*(r-s.card) := by
  have htot := (forced_summands hr h hd hl).1
  have hcard : s.card ≤ r := by simpa using card_le_card hs
  have hup := part_bound (d := d) A B D s
  have hcomp := split_rank hr hs
  have he := (saturated (block_sub d T (part A B D s)) (by omega)).1
  omega

def doubleDrop (d : ℕ) (T : Table) : Set (Grid d → ℝ) :=
  {z | ∃ a b c : ℕ → ℝ, crop d (atom a b c) = z ∧
    (block d (T - atom a b c)).rank + 4 ≤ 3*d ∧
    crop d (T - atom a b c) ∈ Submodule.span ℝ
      {w | ∃ e f g : ℕ → ℝ, crop d (atom e f g) = w ∧
        (block d (T - atom a b c - atom e f g)).rank + 6 ≤ 3*d}}

theorem double_obstruction {d : ℕ} {T : Table} (hd : Even d) (h : ¬ Large d T) :
    crop d T ∈ Submodule.span ℝ (doubleDrop d T) := by
  unfold Large at h
  push Not at h
  obtain ⟨r,A,B,D,hr,ht⟩ := h
  let F := fun l => atom (A · l) (B · l) (D · l)
  have hsum : crop d T = ∑ l ∈ range r, crop d (F l) := by
    funext x
    simp only [Finset.sum_apply]
    exact hr _ x.1.isLt _ x.2.1.isLt _ x.2.2.isLt
  rw [hsum]
  apply Submodule.sum_mem
  intro l hl
  apply Submodule.subset_span
  obtain ⟨m,hm⟩ := hd
  refine ⟨(A · l),(B · l),(D · l),rfl,?_,?_⟩
  · have := drop_rank hr l hl
    have := mem_range.mp hl
    omega
  · have he : crop d (T - F l) = ∑ k ∈ (range r).erase l, crop d (F k) := by
      change crop d T - crop d (F l) = _
      rw [hsum, ← sum_erase_add _ _ hl,add_sub_cancel_right]
    rw [show atom (A · l) (B · l) (D · l) = F l from rfl,he]
    apply Submodule.sum_mem
    intro k hk
    apply Submodule.subset_span
    refine ⟨(A · k),(B · k),(D · k),rfl,?_⟩
    obtain ⟨hkl,hk'⟩ := mem_erase.mp hk
    have hs : ({l,k} : Finset ℕ) ⊆ range r := by
      intro m hm'
      rcases mem_insert.mp hm' with hml | hmk
      · exact hml.symm ▸ hl
      · exact (mem_singleton.mp hmk).symm ▸ hk'
    have hc : ({l,k} : Finset ℕ).card = 2 := by simp [Ne.symm hkl]
    have hcard := card_le_card hs
    rw [hc,card_range] at hcard
    have eq : T - F l - F k = T - part A B D {l,k} := by
      funext i j t
      simp [F,part,atom,Ne.symm hkl,sub_sub]
    change (block d (T - F l - F k)).rank + 6 ≤ 3*d
    rw [eq]
    have hh := split_rank hr hs
    rw [hc] at hh
    omega
end
end GN55
#print axioms GN55.every_subset
#print axioms GN55.double_obstruction

namespace GN55
open Matrix
noncomputable section

theorem joint_failure {n : ℕ} (h : ¬ tests n) :
    integerRelations n ∧
    (∀ a, bitTest (integerBlock n) a ∧ bitTest (integerBlock n)ᵀ a) ∧
    (∀ rev : Bool, ∃ (a b : Ix (size n)) (x y : Ix (size n) → ℚ),
      PrimeBalance n rev x ∧ PrimeBalance n rev y ∧
      x a = 1 ∧ x b = 0 ∧ y a = 0 ∧ y b = 1) := by
  have hw : ¬ witness n := fun h' => h (Or.inl h')
  exact ⟨(arithmetic_iff n).mp hw, arithmetic_lift hw, fun rev => two_prime_balances hw rev ℚ⟩

def residual (n : ℕ) : Prop :=
  integerRelations n ∧
  (∀ u : Fin 3 → ℂ, 4*(mix (realWeights u) (size n) (freq n)).rank <
    3*size n + 2*(mix u (size n) (freq n)).rank) ∧
  crop (size n) (freq n) ∈ Submodule.span ℝ (doubleDrop (size n) (freq n))

theorem residual_failure {n : ℕ} (h : residual n) : ¬ tests n := by
  rintro (hw | ⟨u,hu⟩ | hn)
  · exact (arithmetic_iff n).mpr h.1 hw
  · exact (h.2.1 u).not_ge hu
  · apply hn
    refine Submodule.span_mono ?_ h.2.2
    rintro w ⟨a,b,c,he,hr,_⟩
    exact ⟨a,b,c,he,hr⟩

theorem reduced_iff : frozen ↔
    ∀ n, 65536 ≤ n → Even n → residual n → Large (size n) (freq n) := by
  rw [remaining_iff]
  constructor
  · exact fun h n hn he hr => h n hn he (residual_failure hr)
  · intro h n hn he hnt
    by_contra hsmall
    apply hsmall
    apply h n hn he
    refine ⟨(joint_failure hnt).1,?_,double_obstruction (size_even hn) hsmall⟩
    intro u
    exact lt_of_not_ge fun hu => hnt (Or.inr (Or.inl ⟨u,hu⟩))

end
end GN55
#print axioms GN55.joint_failure
#print axioms GN55.residual_failure
#print axioms GN55.reduced_iff

namespace GN55
open Matrix Finset Module
noncomputable section
variable {d r : ℕ} {T : Table} {A B D : Factors}
abbrev View (d : ℕ) := (Grid d → ℝ) →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ

theorem rank_add (U V : Matrix (Fin d) (Fin d) ℝ) :
    (U+V).rank ≤ U.rank + V.rank := by
  let P := LinearMap.range U.mulVecLin
  let Q := LinearMap.range V.mulVecLin
  have h : LinearMap.range (U+V).mulVecLin ≤ P ⊔ Q := by
    rintro _ ⟨x,rfl⟩
    exact Submodule.mem_sup.mpr ⟨_,⟨x,rfl⟩,_,⟨x,rfl⟩,by simp⟩
  exact (Submodule.finrank_mono h).trans
    (Submodule.finrank_add_le_finrank_add_finrank P Q)

theorem rank_sum {α : Type} (s : Finset α) (f : α → Matrix (Fin d) (Fin d) ℝ) :
    (∑ i ∈ s, f i).rank ≤ ∑ i ∈ s, (f i).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rank_zero]
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (rank_add _ _).trans (Nat.add_le_add_left ih _)

def term (d : ℕ) (A B D : Factors) (l : ℕ) :=
  crop d (atom (A · l) (B · l) (D · l))

theorem crop_sum (hr : Rep d r T A B D) :
    crop d T = ∑ l ∈ range r, term d A B D l := by
  funext x
  simp only [Finset.sum_apply]
  exact hr _ x.1.isLt _ x.2.1.isLt _ x.2.2.isLt

theorem projection_sum (hr : Rep d r T A B D) (F : View d) :
    (F (crop d T)).rank ≤ ∑ l ∈ range r, (F (term d A B D l)).rank := by
  rw [crop_sum hr,map_sum]
  exact rank_sum _ _

def slice (d : ℕ) (u : Fin 3 → ℝ) : View d where
  toFun v := Matrix.of fun i j => ∑ t : Fin 3, u t * v (i,j,t)
  map_add' v w := by ext; simp [mul_add, sum_add_distrib]
  map_smul' z v := by
    ext
    simp [mul_sum, mul_left_comm]

def dot3 (u : Fin 3 → ℝ) (c : ℕ → ℝ) := ∑ t : Fin 3, u t * c t

theorem slice_atom (u : Fin 3 → ℝ) (a b c : ℕ → ℝ) :
    slice d u (crop d (atom a b c)) =
      vecMulVec (fun i : Fin d => a i * dot3 u c) (fun j : Fin d => b j) := by
  ext i j
  simp only [slice, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, crop, atom,
    vecMulVec, dot3, mul_sum, sum_mul]
  apply sum_congr rfl
  intro t _
  ring

theorem plane_capacity (hr : Rep d r T A B D) (u : Fin 3 → ℝ)
    (s : Finset ℕ) (hs : s ⊆ range r) (hz : ∀ l ∈ s, dot3 u (D · l) = 0) :
    s.card + (slice d u (crop d T)).rank ≤ r := by
  have h := projection_sum hr (slice d u)
  let f := fun l => (slice d u (term d A B D l)).rank
  have he : ∑ l ∈ s, f l = 0 := by
    apply sum_eq_zero
    intro l hl
    have he : slice d u (term d A B D l) = 0 := by
      ext i j
      simp [term,slice_atom,hz l hl,vecMulVec]
    unfold f
    rw [he,Matrix.rank_zero]
  have hb : ∑ l ∈ range r \ s, f l ≤ (range r \ s).card := by
    calc
      _ ≤ ∑ _ ∈ range r \ s, 1 := by
        apply sum_le_sum
        intro l _
        unfold f term
        rw [slice_atom]
        exact Matrix.rank_vecMulVec_le _ _
      _ = _ := by simp
  have hsum := sum_sdiff hs (f := f)
  have hc := card_le_card hs
  rw [card_range] at hc
  rw [card_sdiff_of_subset hs, card_range] at hb
  change (slice d u (crop d T)).rank ≤ ∑ i ∈ range r, f i at h
  omega
end
end GN55
#print axioms GN55.plane_capacity

namespace GN55
open Matrix Finset
noncomputable section
variable {d r : ℕ} {T : Table} {A B D : Factors}

def feasible (M : Matrix (Ix d) (Ix d) ℝ) (c : ℕ → ℝ) :
    Submodule ℝ (ℕ → ℝ) where
  carrier := {b | ∀ x, M *ᵥ x = 0 → aligned c (proj3 b x)}
  zero_mem' := by
    intro x _ t u
    simp [proj3]
  add_mem' := by
    intro b b' hb hb' x hx t u
    have hsum (t : Fin 3) : proj3 (b+b') x t = proj3 b x t + proj3 b' x t := by
      simp [proj3, add_mul, sum_add_distrib]
    rw [hsum, hsum, mul_add, mul_add, hb x hx t u, hb' x hx t u]
  smul_mem' := by
    intro z b hb x hx t u
    have hsm (t : Fin 3) : proj3 (z • b) x t = z * proj3 b x t := by
      simp [proj3, mul_assoc, mul_sum]
    rw [hsm,hsm,mul_left_comm, hb x hx t u, mul_left_comm]

def allowed (d : ℕ) (T : Table) : Set (Grid d → ℝ) :=
  {w | ∃ a b c : ℕ → ℝ, a ∈ feasible (block d T)ᵀ c ∧ b ∈ feasible (block d T) c ∧
     crop d (atom a b c) = w}

theorem no_scalar_gain (h : (block d T).rank + 2 = 3*d)
    (hs : crop d T ∈ Submodule.span ℝ (doubleDrop d T)) :
    crop d T ∈ Submodule.span ℝ (allowed d T) := by
  refine Submodule.span_mono ?_ hs
  rintro z ⟨a,b,c,he,hc,_⟩
  have hh := both_directions (forced_atom h hc)
  exact ⟨a,b,c,hh.2,hh.1,he⟩

theorem term_allowed (hr : Rep d r T A B D) (hd : Even d)
    (h : (block d T).rank + 2 = 3*d) (hl : 2*r < 3*d) (l : ℕ) (hm : l ∈ range r) :
    term d A B D l ∈ allowed d T := by
  have hh := both_directions ((forced_summands hr h hd hl).2 l hm)
  exact ⟨_,_,_,hh.2,hh.1,rfl⟩

def budget (d : ℕ) (T : Table) : Prop :=
  ∀ (k m : ℕ) (F : Fin k → View d),
    (∀ z ∈ allowed d T, (∑ i, (F i z).rank) ≤ m) →
    2 * (∑ i, (F i (crop d T)).rank) + 2*m ≤ 3*d*m

theorem budget_bound (hr : Rep d r T A B D)
    (k m : ℕ) (F : Fin k → View d)
    (hf : ∀ l ∈ range r, (∑ i, (F i (term d A B D l)).rank) ≤ m) :
    (∑ i, (F i (crop d T)).rank) ≤ r*m := by
  calc
    _ ≤ ∑ i, ∑ l ∈ range r, (F i (term d A B D l)).rank :=
      sum_le_sum fun i _ => projection_sum hr (F i)
    _ = ∑ l ∈ range r, ∑ i, (F i (term d A B D l)).rank := sum_comm
    _ ≤ ∑ _ ∈ range r, m := sum_le_sum hf
    _ = _ := by simp

theorem budget_necessary (hd : Even d) (h : (block d T).rank + 2 = 3*d)
    (hs : ¬ Large d T) : budget d T := by
  unfold Large at hs
  push Not at hs
  obtain ⟨r,A,B,D,hr,hl⟩ := hs
  intro k m F hf
  have hb := budget_bound hr k m F fun l hm => hf _ (term_allowed hr hd h hl l hm)
  have he := (forced_summands hr h hd hl).1
  have eq : 2*r + 2 = 3*d := by omega
  calc
    _ ≤ 2*(r*m) + 2*m := by omega
    _ = (2*r+2)*m := by ring
    _ = _ := by rw [eq]
end
end GN55
#print axioms GN55.no_scalar_gain
#print axioms GN55.budget_necessary

namespace GN55
open Finset
noncomputable section

def addr (d i j t : ℕ) := j + d*(i+d*t)
def modulus (d : ℕ) := d*(d*4)

theorem peel {x d y k z : ℕ} (hd : 0 < d) (hy : y < d) :
    x ≡ y + d*z [MOD d*k] ↔ x%d = y ∧ x/d ≡ z [MOD k] := by
  constructor
  · intro h
    have hl : x ≡ y [MOD d] := Nat.modEq_add_modulus_mul_iff.mp (h.of_dvd (dvd_mul_right d k))
    have hx : x%d = y := Eq.trans (show x%d = y%d from hl) (Nat.mod_eq_of_lt hy)
    refine ⟨hx, Nat.ModEq.mul_left_cancel' hd.ne' ?_⟩
    apply Nat.ModEq.add_left_cancel' y
    rwa [← hx, Nat.mod_add_div, hx]
  · rintro ⟨hx,hq⟩
    have hh := (hq.mul_left' d).add_left (x%d)
    rwa [Nat.mod_add_div, hx] at hh

theorem addr_iff {d i j t p : ℕ} (hi : i < d) (hj : j < d) (ht : t < 4) :
    p/2 ≡ addr d i j t [MOD modulus d] ↔
      p/2/d%d = i ∧ p/2%d = j ∧ p/2/d/d%4 = t := by
  have hd : 0 < d := by omega
  rw [addr,modulus,peel hd hj,peel hd hi,Nat.ModEq,Nat.mod_eq_of_lt ht]
  tauto

theorem good_pair {n p : ℕ} (hp : p ∈ good n) :
    n-p ∈ good n ∧ n-(n-p)=p ∧ p/2 + (n-p)/2 = n/2-1 := by
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hp
  have h₃ := mem_Ico.mp (mem_filter.mp h₁).1
  have h₄ := mem_Ico.mp (mem_filter.mp h₂).1
  have he : n-(n-p)=p := by omega
  have ho := (mem_filter.mp h₁).2.odd_of_ne_two (by omega)
  have ho' := (mem_filter.mp h₂).2.odd_of_ne_two (by omega)
  refine ⟨mem_filter.mpr ⟨h₂,?_⟩,he,?_⟩
  · rwa [he]
  · obtain ⟨a,ha⟩ := ho
    obtain ⟨b,hb⟩ := ho'
    omega

def fiber (n u : ℕ) := (good n).filter fun p => p/2 ≡ u [MOD modulus (size n)]

theorem fiber_pair {n u v : ℕ} (h : n/2-1 ≡ u+v [MOD modulus (size n)])
    {p : ℕ} (hp : p ∈ fiber n u) : n-p ∈ fiber n v := by
  obtain ⟨hg,hu⟩ := mem_filter.mp hp
  obtain ⟨hg',_,he⟩ := good_pair hg
  exact mem_filter.mpr ⟨hg',hu.add_left_cancel (he.symm ▸ h)⟩

theorem reflection {n i j t i' j' t' : ℕ}
    (hi : i < size n) (hj : j < size n) (ht : t < 4)
    (hi' : i' < size n) (hj' : j' < size n) (ht' : t' < 4)
    (h : n/2-1 ≡ addr (size n) i j t + addr (size n) i' j' t' [MOD modulus (size n)]) :
    freq n i j t = freq n i' j' t' := by
  have he : (fiber n (addr (size n) i j t)).card =
      (fiber n (addr (size n) i' j' t')).card := by
    apply card_bij' (fun p _ => n-p) (fun p _ => n-p)
    · exact fun _ hp => fiber_pair h hp
    · rw [Nat.add_comm (addr _ i j t)] at h
      exact fun _ hp => fiber_pair h hp
    · exact fun _ hp => (good_pair (mem_filter.mp hp).1).2.1
    · exact fun _ hp => (good_pair (mem_filter.mp hp).1).2.1
  simp only [fiber, addr_iff hi hj ht, addr_iff hi' hj' ht'] at he
  exact congrArg Nat.cast he
end
end GN55
#print axioms GN55.reflection

namespace GN55
open Matrix Finset
noncomputable section

def mirrorClass (n : ℕ) := n/2 ≡ 3*(size n)^2 [MOD modulus (size n)]

theorem reversed_freq {n : ℕ} (hn : 65536 ≤ n) (hm : mirrorClass n)
    (i j : Fin (size n)) (t : Fin 3) :
    freq n i j t = freq n i.rev j.rev t.rev := by
  apply reflection i.isLt j.isLt (by omega) i.rev.isLt j.rev.isLt (by omega)
  apply Nat.ModEq.add_left_cancel' 1
  rw [show 1+(n/2-1) = n/2 by omega]
  have hi : i.val + i.rev.val + 1 = size n := by simp [Fin.rev]; omega
  have hj : j.val + j.rev.val + 1 = size n := by simp [Fin.rev]; omega
  have ht : t.val + t.rev.val = 2 := by simp [Fin.rev]; omega
  have he : 1+(addr (size n) i j t + addr (size n) i.rev j.rev t.rev) = 3*(size n)^2 := by
    unfold addr
    linear_combination hj + (size n) * hi + (size n)^2 * ht
  rw [he]
  exact hm

def reverseWeight (u : Fin 3 → ℝ) := fun t : Fin 3 => u t.rev

theorem mirror_slice {n : ℕ} (hn : 65536 ≤ n) (hm : mirrorClass n) (u : Fin 3 → ℝ) :
    slice (size n) (reverseWeight u) (crop (size n) (freq n)) =
    (slice (size n) u (crop (size n) (freq n))).submatrix Fin.rev Fin.rev := by
  ext i j
  simp only [slice, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, crop,
    reverseWeight, Matrix.submatrix_apply]
  apply Fintype.sum_equiv (Fin.revPerm (n := 3))
  intro t
  exact congrArg (u t.rev * ·) (reversed_freq hn hm i j t)

theorem mirror_capacity {n r : ℕ} {A B D : Factors} (hn : 65536 ≤ n) (hm : mirrorClass n)
    (hr : Rep (size n) r (freq n) A B D) (u : Fin 3 → ℝ) (s : Finset ℕ)
    (hs : s ⊆ range r) (hz : ∀ l ∈ s, dot3 (reverseWeight u) (D · l) = 0) :
    s.card + (slice (size n) u (crop (size n) (freq n))).rank ≤ r := by
  have h := plane_capacity hr (reverseWeight u) s hs hz
  rw [mirror_slice hn hm] at h
  simpa only [show (Fin.rev : Fin (size n) → Fin (size n)) = ⇑Fin.revPerm from rfl,
    Matrix.rank_submatrix] using h
end
end GN55
#print axioms GN55.mirror_capacity

namespace GN55
open Matrix Module
noncomputable section
variable {α β γ δ : Type} [Fintype β] [Fintype γ] [Fintype δ]

theorem rank_product (P : Matrix α β ℝ) (B : Matrix β γ ℝ) :
    (P*B).rank + finrank ℝ ↥(LinearMap.range B.mulVecLin ⊓ LinearMap.ker P.mulVecLin) =
    B.rank := by
  let U := LinearMap.range B.mulVecLin
  have he := (P.mulVecLin.domRestrict U).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, ← Submodule.finrank_map_subtype_eq,
    Submodule.map_comap_subtype] at he
  rw [Matrix.rank, Matrix.mulVecLin_mul, LinearMap.range_comp]
  exact he

theorem frobenius (P : Matrix α β ℝ) (B : Matrix β γ ℝ) (Q : Matrix γ δ ℝ) :
    (P*B).rank + (B*Q).rank ≤ B.rank + (P*B*Q).rank := by
  have h := rank_product P B
  have h' := rank_product P (B*Q)
  rw [← Matrix.mul_assoc] at h'
  have hsub : LinearMap.range (B*Q).mulVecLin ≤ LinearMap.range B.mulVecLin := by
    rw [Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  have := Submodule.finrank_mono (inf_le_inf_left (LinearMap.ker P.mulVecLin) hsub)
  rw [inf_comm,inf_comm (LinearMap.ker P.mulVecLin)] at this
  omega

theorem rectangular_add (U V : Matrix α β ℝ) :
    (U+V).rank ≤ U.rank + V.rank := by
  let P := LinearMap.range U.mulVecLin
  let Q := LinearMap.range V.mulVecLin
  have h : LinearMap.range (U+V).mulVecLin ≤ P ⊔ Q := by
    rintro _ ⟨x,rfl⟩
    exact Submodule.mem_sup.mpr ⟨_,⟨x,rfl⟩,_,⟨x,rfl⟩,by simp⟩
  exact (Submodule.finrank_mono h).trans
    (Submodule.finrank_add_le_finrank_add_finrank P Q)

variable {d : ℕ}
abbrev Sq (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

theorem stack_bound (P Q U V : Sq d) :
    (P*(U+V)).rank + (U*Q).rank ≤ U.rank + (P*V).rank + (P*(U+V)*Q).rank := by
  let C := fromRows (P*(U+V)) U
  let L := fromCols (1 : Sq d) (0 : Sq d)
  let H := fromCols (0 : Sq d) (1 : Sq d)
  have hl : L * C = P*(U+V) := by simp [L,C,fromCols_mul_fromRows]
  have hh : H * C = U := by simp [H,C,fromCols_mul_fromRows]
  have low := rank_mul_le_right H (C * Q)
  rw [← Matrix.mul_assoc,hh] at low
  have hb := frobenius L C Q
  rw [hl] at hb
  have hc : C.rank ≤ U.rank + (P*V).rank := by
    let E := fromRows P (1 : Sq d)
    let G := fromRows (1 : Sq d) (0 : Sq d)
    have he : C = E * U + G * (P*V) := by
      ext (i|i) j <;> simp [C,E,G,fromRows_mul,Matrix.mul_add]
    rw [he]
    exact (rectangular_add _ _).trans
      (Nat.add_le_add (rank_mul_le_right _ _) (rank_mul_le_right _ _))
  omega

theorem tangent_factor [Fintype α] (X Y U P Q : Sq d) (L : Matrix (Fin d) α ℝ)
    (R : Matrix α (Fin d) ℝ) (D : Matrix α α ℝ)
    (hx : X = U + L*D*R) (hy : Y = L*R) (hp : P*Y = 0) (hq : Y*Q = 0) :
    (P*X).rank + (X*Q).rank + Y.rank ≤ U.rank + Fintype.card α + (P*X*Q).rank := by
  have h1 := stack_bound P Q U (L*D*R)
  rw [← hx] at h1
  have h2 : (P*(L*D*R)).rank ≤ (P*L).rank := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
    exact (rank_mul_le_left _ _).trans (rank_mul_le_left _ _)
  have h3 : (X*Q).rank ≤ (U*Q).rank + (R*Q).rank := by
    rw [hx, Matrix.add_mul, Matrix.mul_assoc (L*D)]
    exact (rank_add _ _).trans (Nat.add_le_add_left (rank_mul_le_right _ _) _)
  have h4 := rank_mul_ge (P*L) R
  rw [Matrix.mul_assoc, ← hy, hp, rank_zero] at h4
  have h5 := frobenius L R Q
  rw [← hy,hq,rank_zero] at h5
  omega
end
end GN55
#print axioms GN55.tangent_factor

namespace GN55
open Matrix Finset
noncomputable section
variable {d r : ℕ} {T : Table} {A B D : Factors}

theorem tangent (hr : Rep d r T A B D) (u v : Fin 3 → ℝ)
    (P Q : Sq d) (hp : P * slice d v (crop d T) = 0)
    (hq : slice d v (crop d T) * Q = 0) :
    let X := slice d u (crop d T)
    let Y := slice d v (crop d T)
    (P*X).rank + (X*Q).rank + Y.rank ≤ r + (P*X*Q).rank := by
  intro X Y
  let f := fun l => dot3 v (D · l)
  let g := fun l => dot3 u (D · l)
  let s := (range r).filter fun l => f l ≠ 0
  let L : Matrix (Fin d) s ℝ := Matrix.of fun i l => A i l.val * f l.val
  let R : Matrix s (Fin d) ℝ := Matrix.of fun l j => B j l.val
  let C : Matrix s s ℝ := diagonal fun l => g l.val / f l.val
  let U := ∑ l ∈ range r \ s, slice d u (term d A B D l)
  have hs : s ⊆ range r := filter_subset _ _
  have hu : U.rank ≤ (range r \ s).card := by
    refine (rank_sum _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ range r \ s, 1 := by
        apply sum_le_sum
        intro l _
        unfold term
        rw [slice_atom]
        exact Matrix.rank_vecMulVec_le _ _
      _ = _ := by simp
  have hy : Y = L * R := by
    unfold Y
    rw [crop_sum hr,map_sum,← sum_subset hs]
    · ext i j
      rw [Matrix.sum_apply, ← Finset.sum_coe_sort, Matrix.mul_apply]
      apply sum_congr rfl
      intro l _
      simp [term,slice_atom,L,R,vecMulVec,f]
    · intro l hl hn
      have hz : f l = 0 := by
        by_contra hne
        exact hn (mem_filter.mpr ⟨hl,hne⟩)
      ext i j
      simp [term,slice_atom,vecMulVec,show dot3 v (D · l) = 0 from hz]
  have hx : X = U + L*C*R := by
    unfold X
    rw [crop_sum hr,map_sum,← sum_sdiff hs]
    congr 1
    ext i j
    rw [Matrix.sum_apply, ← Finset.sum_coe_sort, Matrix.mul_apply]
    apply sum_congr rfl
    intro l _
    have hz : f l.val ≠ 0 := (mem_filter.mp l.property).2
    simp only [term,slice_atom,vecMulVec,L,R,C,Matrix.of_apply,Matrix.mul_diagonal]
    change A i l.val * g l.val * B j l.val =
      A i l.val * f l.val * (g l.val / f l.val) * B j l.val
    field_simp
  have h := tangent_factor X Y U P Q L R C hx hy hp hq
  rw [Fintype.card_coe] at h
  have hh := card_le_card hs
  rw [card_range] at hh
  rw [card_sdiff_of_subset hs,card_range] at hu
  omega

def tangentBound (d : ℕ) (T : Table) : Prop :=
  ∀ (u v : Fin 3 → ℝ) (P Q : Sq d),
    let X := slice d u (crop d T)
    let Y := slice d v (crop d T)
    P*Y = 0 → Y*Q = 0 →
    2*((P*X).rank + (X*Q).rank + Y.rank) + 2 ≤ 3*d + 2*(P*X*Q).rank

theorem tangent_necessary (hd : Even d) (hs : ¬ Large d T) : tangentBound d T := by
  unfold Large at hs
  push Not at hs
  obtain ⟨r,A,B,D,hr,hl⟩ := hs
  obtain ⟨m,hm⟩ := hd
  intro u v P Q X Y hp hq
  have h : (P*X).rank + (X*Q).rank + Y.rank ≤ r + (P*X*Q).rank :=
    tangent hr u v P Q hp hq
  omega

end
end GN55
#print axioms GN55.tangent
#print axioms GN55.tangent_necessary

namespace GN55
open Matrix Finset
noncomputable section

def absent (T : Table) := ∀ i j, T i j 2 = 0

theorem two_rank (d : ℕ) {T : Table} (ht : absent T) :
    (block d T).rank ≤ 2*d := by
  unfold absent at ht
  let P : Matrix (Ix d) (Fin d) ℝ :=
    Matrix.of fun i k => if i.1 = 2 ∧ i.2 = k then 1 else 0
  let R : Matrix (Fin d) (Ix d) ℝ := Matrix.of fun k j => block d T (2,k) j
  let L : Matrix (Ix d) (Fin d) ℝ := Matrix.of fun i k => block d T i (2,k)
  have eq : block d T = P * R + L * Pᵀ := by
    ext ⟨a,i⟩ ⟨b,j⟩
    simp only [Matrix.add_apply,Matrix.mul_apply,P,R,L,Matrix.transpose_apply,Matrix.of_apply]
    fin_cases a <;> fin_cases b <;> simp [block,skew,ht]
  rw [eq]
  have hP : P.rank ≤ d := by simpa using rank_le_card_width P
  have hr := (rank_mul_le_left P R).trans hP
  have hl := rank_mul_le_right L Pᵀ
  rw [rank_transpose] at hl
  exact (rectangular_add _ _).trans (by omega)

theorem absent_span {d : ℕ} {T : Table} (ht : absent T)
    {S : Set (Grid d → ℝ)}
    (hs : ∀ a b c, c 2 = 0 → crop d (atom a b c) ∈ S) :
    crop d T ∈ Submodule.span ℝ S := by
  let U := fun (i j : Fin d) => crop d (atom (delta i) (delta j) (T i j))
  have he : crop d T = ∑ i, ∑ j, U i j := by
    funext ⟨i,j,t⟩
    simp [Finset.sum_apply,U,crop,atom,delta,ite_mul,Fin.val_inj]
  rw [he]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    Submodule.subset_span (hs _ _ _ (ht i j))

theorem two_double {d : ℕ} (hd : 6 ≤ d) {T : Table} (ht : absent T) :
    crop d T ∈ Submodule.span ℝ (doubleDrop d T) := by
  apply absent_span ht
  unfold absent at ht
  intro a b c hc
  have h1 : absent (T - atom a b c) := by intro i j; simp [atom,ht,hc]
  refine ⟨a,b,c,rfl,?_,?_⟩
  · have := two_rank d h1
    omega
  · apply absent_span h1
    intro e f g hg
    refine ⟨e,f,g,rfl,?_⟩
    have h2 : absent (T - atom a b c - atom e f g) := by
      intro i j
      simp [atom,ht,hc,hg]
    have := two_rank d h2
    omega

end
end GN55
#print axioms GN55.two_rank
#print axioms GN55.two_double

namespace GN55
open Matrix Finset Complex
noncomputable section

def shift (K : Type) [Field K] : Matrix (Fin 8) (Fin 8) K :=
  Matrix.of fun i j => if j.val = i.val + 4 then 1 else 0

theorem shift_square (K : Type) [Field K] : shift K * shift K = 0 := by
  ext i j
  rw [Matrix.mul_apply,Matrix.zero_apply]
  apply sum_eq_zero
  intro k _
  simp only [shift,Matrix.of_apply]
  split_ifs <;> simp
  omega

theorem shift_rank (K : Type) [Field K] : (shift K).rank = 4 := by
  let f := fun i : Fin 4 => (⟨i.val,by omega⟩ : Fin 8)
  let g := fun i : Fin 4 => (⟨i.val+4,by omega⟩ : Fin 8)
  have he : (shift K).submatrix f g = 1 := by
    ext i j
    simp [shift,f,g,Matrix.one_apply,Fin.val_inj,eq_comm]
  have hl := rank_submatrix_le (shift K) f g
  rw [he,rank_one,Fintype.card_fin] at hl
  have hh := rank_mul_ge (shift K) (shift K)
  rw [shift_square, rank_zero,Fintype.card_fin] at hh
  omega

def jordan : Table := fun i j t =>
  if t = 0 then (if i=j then 1 else 0)
  else if t = 1 ∧ j = i+4 then 1 else 0

theorem jordan_mix (u : Fin 3 → ℂ) :
    mix u 8 jordan = u 0 • (1 : Matrix (Fin 8) (Fin 8) ℂ) + u 1 • shift ℂ := by
  ext i j
  simp [mix, Fin.sum_univ_succ,jordan,Matrix.one_apply,shift,Fin.val_inj]
  split_ifs <;> simp

theorem jordan_pencil (u : Fin 3 → ℂ) :
    4*(mix (realWeights u) 8 jordan).rank < 3*8 + 2*(mix u 8 jordan).rank := by
  rw [jordan_mix,jordan_mix]
  by_cases hz : u 0 = 0
  · have he : realWeights u 0 = 0 := by simp [realWeights,hz]
    rw [he,zero_smul,zero_add]
    have hb : (realWeights u 1 • shift ℂ).rank ≤ 4 := by
      by_cases h : realWeights u 1 = 0
      · simp [h,rank_zero]
      rw [rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero h),shift_rank]
    omega
  · let I8 : Matrix (Fin 8) (Fin 8) ℂ := 1
    have he : (u 0 • I8 + u 1 • shift ℂ) * (u 0 • I8 - u 1 • shift ℂ) =
        (u 0 * u 0) • I8 := by
      simp [Matrix.add_mul,Matrix.mul_sub,I8,
        shift_square,smul_smul,mul_comm]
    have hlo := rank_mul_le_left (u 0 • I8 + u 1 • shift ℂ) (u 0 • I8 - u 1 • shift ℂ)
    rw [he,rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero
      (mul_ne_zero hz hz)),show I8 = 1 from rfl,rank_one,Fintype.card_fin] at hlo
    have hup := rank_le_width (realWeights u 0 • I8 + realWeights u 1 • shift ℂ)
    unfold I8 at hup
    omega

theorem jordan_fails_tangent : ¬ tangentBound 8 jordan := by
  intro h
  have hx : slice 8 ![1,0,0] (crop 8 jordan) = 1 := by
    ext i j
    simp [slice, crop, jordan, Fin.sum_univ_succ,Matrix.one_apply,Fin.val_inj]
  have hy : slice 8 ![0,1,0] (crop 8 jordan) = shift ℝ := by
    ext i j
    simp [slice,crop,jordan,Fin.sum_univ_succ,shift]
  specialize h ![1,0,0] ![0,1,0] (shift ℝ) (shift ℝ)
  dsimp only at h
  rw [hx,hy, Matrix.one_mul, Matrix.mul_one, shift_square, rank_zero, shift_rank] at h
  exact (by norm_num at h)

end
end GN55
#print axioms GN55.jordan_pencil
#print axioms GN55.jordan_fails_tangent

namespace GN55
open Matrix
noncomputable section

def abstractResidual (d : ℕ) (T : Table) :=
  (block d T).rank + 2 ≤ 3*d ∧
  (∀ u : Fin 3 → ℂ, 4*(mix (realWeights u) d T).rank <
    3*d + 2*(mix u d T).rank) ∧
  crop d T ∈ Submodule.span ℝ (doubleDrop d T)

theorem old_exact (n : ℕ) :
    residual n ↔ abstractResidual (size n) (freq n) := by
  unfold residual abstractResidual
  rw [← arithmetic_iff,witness_iff,certificate]
  exact and_congr_left fun _ => by omega

theorem strict_example : abstractResidual 8 jordan ∧ ¬ tangentBound 8 jordan ∧
    Large 8 jordan := by
  have ha : absent jordan := by intro i j; simp [jordan]
  have hr := two_rank 8 ha
  refine ⟨⟨by omega,jordan_pencil,two_double (by decide) ha⟩,jordan_fails_tangent,?_⟩
  by_contra hn
  exact jordan_fails_tangent (tangent_necessary (by decide) hn)

def refined (n : ℕ) :=
  residual n ∧ tangentBound (size n) (freq n) ∧
    ((block (size n) (freq n)).rank + 2 = 3*size n → budget (size n) (freq n))

theorem refined_iff : frozen ↔
    ∀ n, 65536 ≤ n → Even n → refined n → Large (size n) (freq n) := by
  rw [reduced_iff]
  constructor
  · exact fun h n hn he hr => h n hn he hr.1
  · intro h n hn he hr
    by_contra hs
    exact hs (h n hn he ⟨hr,tangent_necessary (size_even hn) hs,
      fun hh => budget_necessary (size_even hn) hh hs⟩)

theorem nilpotent_test {d : ℕ} {T : Table} (hd : Even d)
    (u v : Fin 3 → ℝ) (W : Sq d)
    (hinv : W * slice d u (crop d T) = 1)
    (hinv' : slice d u (crop d T) * W = 1)
    (hn : slice d v (crop d T) * W * slice d v (crop d T) = 0)
    (hr : d ≤ 2 * (slice d v (crop d T)).rank) : Large d T := by
  by_contra hs
  let X := slice d u (crop d T)
  let Y := slice d v (crop d T)
  have hx : (Y * W) * X = Y := by rw [Matrix.mul_assoc,show W*X=1 from hinv,Matrix.mul_one]
  have hx' : X * (W * Y) = Y := by rw [← Matrix.mul_assoc,show X*W=1 from hinv',Matrix.one_mul]
  have hy : Y * (W * Y) = 0 := by rw [← Matrix.mul_assoc]; exact hn
  have h := tangent_necessary hd hs u v (Y * W) (W * Y) hn hy
  change 2*(((Y*W)*X).rank + (X*(W*Y)).rank + Y.rank) + 2 ≤
    3*d + 2*((Y*W)*X*(W*Y)).rank at h
  rw [hx,hx',hy,rank_zero] at h
  change d ≤ 2*Y.rank at hr
  omega
end
end GN55
#print axioms GN55.old_exact
#print axioms GN55.strict_example
#print axioms GN55.refined_iff
#print axioms GN55.nilpotent_test

namespace GN55
open Matrix Finset
noncomputable section
variable {d r : ℕ} {T : Table} {A B D : Factors}

def straight (d : ℕ) (M : Sq d) (c : ℕ → ℝ) : Matrix (Ix d) (Ix d) ℝ :=
  Matrix.of fun i j => M i.2 j.2 * skew (c 0) (c 1) (c 2) i.1 j.1

theorem straight_bound (M : Sq d) (c : ℕ → ℝ) :
    (straight d M c).rank ≤ 2*M.rank := by
  obtain ⟨u,v,h⟩ := wedge (c 0) (c 1) (c 2)
  let L := fun z : Fin 3 → ℝ =>
    Matrix.of fun (i : Ix d) (j : Fin d) => if i.2 = j then z i.1 else 0
  have he : straight d M c = L u * M * (L v)ᵀ + L (-v) * M * (L u)ᵀ := by
    ext i j
    simp [straight,Matrix.mul_apply,L,h,ite_mul,mul_ite]
    ring
  have hs (p q : Fin 3 → ℝ) : (L p * M * (L q)ᵀ).rank ≤ M.rank :=
    (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  rw [he,two_mul]
  exact (rectangular_add _ _).trans (Nat.add_le_add (hs _ _) (hs _ _))

def groupMatrix (d : ℕ) (A B : Factors) (w : ℕ → ℝ) (s : Finset ℕ) : Sq d :=
  Matrix.of fun i j => ∑ l ∈ s, A i l * B j l * w l

theorem group_exact (hr : Rep d r T A B D) (hd : Even d)
    (h : (block d T).rank + 2 = 3*d) (hl : 2*r < 3*d)
    {s : Finset ℕ} (hs : s ⊆ range r) (c w : ℕ → ℝ)
    (hc : ∀ l ∈ s, ∀ t : Fin 3, D t l = w l * c t) :
    (groupMatrix d A B w s).rank = s.card := by
  have h1 := (every_subset hr h hd hl hs).1
  have he : block d (part A B D s) = straight d (groupMatrix d A B w s) c := by
    ext ⟨a,i⟩ ⟨b,j⟩
    have eq (t : Fin 3) : part A B D s i j t = groupMatrix d A B w s i j * c t := by
      simp only [part,groupMatrix,Matrix.of_apply,sum_mul]
      apply sum_congr rfl
      intro l hl'
      rw [hc l hl' t]
      ring
    have e0 : part A B D s i j 0 = groupMatrix d A B w s i j * c 0 := eq 0
    have e1 : part A B D s i j 1 = groupMatrix d A B w s i j * c 1 := eq 1
    have e2 : part A B D s i j 2 = groupMatrix d A B w s i j * c 2 := eq 2
    fin_cases a <;> fin_cases b <;> simp [block,straight,e0,e1,e2,skew]
  rw [he] at h1
  have hh := straight_bound (groupMatrix d A B w s) c
  let U := fun l => vecMulVec (fun i : Fin d => A i l) (fun j : Fin d => B j l * w l)
  have heq : groupMatrix d A B w s = ∑ l ∈ s, U l := by
    ext i j
    simp [groupMatrix,Matrix.sum_apply,U,vecMulVec,mul_assoc]
  have hu : (groupMatrix d A B w s).rank ≤ s.card := by
    rw [heq]
    apply (rank_sum s U).trans
    simpa using sum_le_sum (s := s) (f := fun l => (U l).rank) (g := fun _ => 1)
      (fun l _ => Matrix.rank_vecMulVec_le _ _)
  omega
end
end GN55
#print axioms GN55.group_exact

namespace GN55
open Matrix Finset Module
noncomputable section
variable {d r : ℕ} {T : Table} {A B D : Factors}

def restrictD (d : ℕ) : (ℕ → ℝ) →ₗ[ℝ] (Fin d → ℝ) where
  toFun b j := b j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def room (K : Matrix (Ix d) (Ix d) ℝ) (c : ℕ → ℝ) :=
  finrank ℝ ((feasible K c).map (restrictD d))

theorem rescale_factor {K : Matrix (Ix d) (Ix d) ℝ} {c f b : ℕ → ℝ} {w : ℝ}
    (h : ∀ t : Fin 3, f t = w * c t) (hb : b ∈ feasible K f) :
    w • b ∈ feasible K c := by
  intro x hx t u
  have he := hb x hx t u
  rw [h t,h u] at he
  have hc (t : Fin 3) : proj3 (w • b) x t = w * proj3 b x t := by
    simp [proj3, mul_assoc, mul_sum]
  rw [hc,hc]
  linear_combination he

theorem room_bound (K : Matrix (Ix d) (Ix d) ℝ) (c w : ℕ → ℝ) (s : Finset ℕ)
    (ha : ∀ l ∈ s, w l • (A · l) ∈ feasible K c) :
    (groupMatrix d A B w s).rank ≤ room K c := by
  rw [Matrix.rank_eq_finrank_span_cols]
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  have eq : (groupMatrix d A B w s).col j =
      ∑ l ∈ s, B j l • (restrictD d (w l • (A · l))) := by
    funext i
    simp only [Matrix.col_apply, groupMatrix, Matrix.of_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, restrictD,LinearMap.coe_mk,AddHom.coe_mk]
    apply sum_congr rfl
    intro l _
    ring
  rw [eq]
  apply Submodule.sum_mem
  intro l hl
  exact Submodule.smul_mem _ _ (Submodule.mem_map.mpr ⟨_,ha l hl,rfl⟩)

theorem common_capacity (hr : Rep d r T A B D) (hd : Even d)
    (h : (block d T).rank + 2 = 3*d) (hl : 2*r < 3*d)
    {s : Finset ℕ} (hs : s ⊆ range r) (c w : ℕ → ℝ)
    (hc : ∀ l ∈ s, ∀ t : Fin 3, D t l = w l * c t) :
    s.card ≤ min (room (block d T)ᵀ c) (room (block d T) c) := by
  have hh := (forced_summands hr h hd hl).2
  have he := group_exact hr hd h hl hs c w hc
  have ht : (groupMatrix d A B w s)ᵀ = groupMatrix d B A w s := by
    ext i j
    simp [groupMatrix,mul_comm]
  rw [← he]
  apply le_min
  · apply room_bound
    intro l hmem
    exact rescale_factor (hc l hmem) (both_directions (hh l (hs hmem))).2
  · rw [← rank_transpose,ht]
    apply room_bound
    intro l hmem
    exact rescale_factor (hc l hmem) (both_directions (hh l (hs hmem))).1
end
end GN55
#print axioms GN55.common_capacity

namespace GN55
open Matrix Finset
noncomputable section
variable {d r : ℕ} {T : Table} {A B D : Factors}

def quota (d : ℕ) (T : Table) (c : ℕ → ℝ) (u : Fin 3 → ℝ) :=
  min (min (room (block d T)ᵀ c) (room (block d T) c))
    ((3*d-2)/2 - (slice d u (crop d T)).rank)

theorem quota_bound (hr : Rep d r T A B D) (hd : Even d)
    (h : (block d T).rank + 2 = 3*d) (hl : 2*r < 3*d)
    {s : Finset ℕ} (hs : s ⊆ range r) (c w : ℕ → ℝ)
    (hc : ∀ l ∈ s, ∀ t : Fin 3, D t l = w l * c t)
    (u : Fin 3 → ℝ) (hu : dot3 u c = 0) : s.card ≤ quota d T c u := by
  apply le_min (common_capacity hr hd h hl hs c w hc)
  have he : ∀ l ∈ s, dot3 u (D · l) = 0 := by
    intro l hm
    rw [← mul_zero (w l), ← hu]
    unfold dot3
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro t _
    change u t * D t l = _
    rw [hc l hm t,mul_left_comm]
  have hb := plane_capacity hr u s hs he
  have hh := (forced_summands hr h hd hl).1
  omega

def directionTest (d : ℕ) (T : Table) : Prop :=
  ∀ (k : ℕ) (c : Fin (k+1) → ℕ → ℝ) (u : Fin (k+1) → Fin 3 → ℝ) (F : View d),
    (∀ i, dot3 (u i) (c i) = 0) →
    (∀ a b e, a ∈ feasible (block d T)ᵀ e → b ∈ feasible (block d T) e →
      F (crop d (atom a b e)) ≠ 0 →
      (F (crop d (atom a b e))).rank ≤ 1 ∧
      ∃ i w, ∀ t : Fin 3, e t = w * c i t) →
    (F (crop d T)).rank ≤ ∑ i, quota d T (c i) (u i)

theorem direction_necessary (hd : Even d) (h : (block d T).rank + 2 = 3*d)
    (hs : ¬ Large d T) : directionTest d T := by
  classical
  unfold Large at hs
  push Not at hs
  obtain ⟨r,A,B,D,hr,hl⟩ := hs
  intro k c u F hu hf
  let f := fun l => F (term d A B D l)
  let s := (range r).filter fun l => f l ≠ 0
  have hs' : s ⊆ range r := filter_subset _ _
  have hv (l : ℕ) (hm : l ∈ s) : (f l).rank ≤ 1 ∧
      ∃ i w, ∀ t : Fin 3, D t l = w * c i t := by
    have hc := both_directions ((forced_summands hr h hd hl).2 l (hs' hm))
    exact hf (A · l) (B · l) (D · l) hc.2 hc.1 (mem_filter.mp hm).2
  have hb : (F (crop d T)).rank ≤ s.card := by
    apply (projection_sum hr F).trans
    change (∑ l ∈ range r, (f l).rank) ≤ s.card
    rw [← sum_subset hs']
    · simpa using sum_le_sum (s := s) (f := fun l => (f l).rank) (g := fun _ => 1)
        (fun l hm => (hv l hm).1)
    · intro l hm hn
      have he : f l = 0 := by
        by_contra hne
        exact hn (mem_filter.mpr ⟨hm,hne⟩)
      rw [he,rank_zero]
  choose! j w hw using fun l hm => (hv l hm).2
  apply hb.trans
  rw [card_eq_sum_card_fiberwise (f := j) (t := univ) (s := s) (fun _ _ => mem_univ _)]
  apply sum_le_sum
  intro i _
  have hsub : s.filter (fun l => j l = i) ⊆ range r :=
    (filter_subset _ _).trans hs'
  apply quota_bound hr hd h hl hsub (c i) w _ (u i) (hu i)
  intro l hm t
  obtain ⟨hmem,he⟩ := mem_filter.mp hm
  rw [← he]
  exact hw l hmem t
end
end GN55
#print axioms GN55.direction_necessary

namespace GN55

def constrained (n : ℕ) : Prop :=
  refined n ∧ ((block (size n) (freq n)).rank + 2 = 3*size n →
    directionTest (size n) (freq n))

theorem constrained_iff : frozen ↔
    ∀ n, 65536 ≤ n → Even n → constrained n → Large (size n) (freq n) := by
  rw [refined_iff]
  constructor
  · exact fun h n hn he htest => h n hn he htest.1
  · intro h n hn he htest
    by_contra hs
    exact hs (h n hn he ⟨htest,fun hh => direction_necessary (size_even hn) hh hs⟩)

end GN55
#print axioms GN55.constrained_iff

namespace GN55
open Finset
noncomputable section

def prime3 (p : ℕ) : ℤ := if 3 ≤ p ∧ p.Prime then 1 else 0
def weighted (n : ℕ) (f : ℕ → ℤ) := ∑ p ∈ good n, f p

theorem good_iff (n p : ℕ) :
    p ∈ good n ↔ (3 ≤ p ∧ p.Prime) ∧ (3 ≤ n-p ∧ (n-p).Prime) := by
  simp only [good,mem_filter,mem_Ico]
  constructor
  · tauto
  · rintro ⟨⟨hp,ha⟩,hq,hb⟩
    exact ⟨⟨⟨hp, by omega⟩,ha⟩,⟨hq,by omega⟩,hb⟩

theorem weighted_range (n m : ℕ) (f : ℕ → ℤ) (hm : n ≤ m+2) :
    weighted n f = ∑ p ∈ range m, f p * prime3 p * prime3 (n-p) := by
  have he : good n = (range m).filter fun p =>
      (3 ≤ p ∧ p.Prime) ∧ (3 ≤ n-p ∧ (n-p).Prime) := by
    ext p
    rw [good_iff,mem_filter,mem_range]
    exact ⟨fun h => ⟨by have := h.2.1; omega,h⟩,fun h => h.2⟩
  rw [weighted,he,sum_filter]
  apply sum_congr rfl
  intro p _
  unfold prime3
  split_ifs <;> simp_all

def dprime (p : ℕ) := prime3 (p+2) - prime3 p
def drift (n : ℕ) (f : ℕ → ℤ) :=
  ∑ p ∈ range n, f p * prime3 p * dprime (n-p)

theorem shift_second (n : ℕ) (f : ℕ → ℤ) :
    weighted (n+2) f - weighted n f = drift n f := by
  rw [weighted_range (n+2) n f le_rfl,weighted_range n n f (by omega),← sum_sub_distrib]
  apply sum_congr rfl
  intro p hp
  have := mem_range.mp hp
  rw [dprime, show n+2-p=n-p+2 by omega, mul_sub]

theorem shift_first (n : ℕ) (f : ℕ → ℤ) :
    weighted (n+2) f = ∑ p ∈ range n, f (p+2) * prime3 (p+2) * prime3 (n-p) := by
  rw [weighted_range (n+2) (2+n) f (by omega),sum_range_add]
  have hzero : (∑ p ∈ range 2, f p * prime3 p * prime3 (n+2-p)) = 0 := by
    apply sum_eq_zero
    intro p hp
    have := mem_range.mp hp
    simp [prime3,show ¬3 ≤ p by omega]
  rw [hzero,zero_add]
  apply sum_congr rfl
  intro p _
  rw [Nat.add_comm 2 p,Nat.add_sub_add_right]

theorem shift_identity (n : ℕ) (f : ℕ → ℤ) :
    drift n f = weighted n (fun p => f (p+2) - f p) +
        ∑ p ∈ range n, f (p+2) * dprime p * prime3 (n-p) := by
  rw [← shift_second,shift_first,weighted_range n n f (by omega),
    weighted_range n n _ (by omega),← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  unfold dprime
  ring

def mark (d i j t p : ℕ) : ℤ :=
  if p/2/d%d=i ∧ p/2%d=j ∧ p/2/d/d%4=t then 1 else 0

theorem mark_sum (n i j t : ℕ) : weighted n (mark (size n) i j t) = raw n i j t := by
  unfold weighted mark raw
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem cell_shift {n : ℕ} (hd : size (n+2)=size n) (i j t : ℕ) :
    raw (n+2) i j t - raw n i j t = drift n (mark (size n) i j t) := by
  rw [← mark_sum,← mark_sum,hd,shift_second]
end
end GN55
#print axioms GN55.shift_identity
#print axioms GN55.cell_shift

namespace GN55
open Finset
noncomputable section

theorem mark_next {d i j t I J T : ℕ}
    (hi : i < d) (hj : j < d) (ht : t < 4)
    (hI : I < d) (hJ : J < d) (hT : T < 4)
    (he : addr d i j t + 1 ≡ addr d I J T [MOD modulus d]) (p : ℕ) :
    mark d I J T (p+2) = mark d i j t p := by
  have hh : (p+2)/2 ≡ addr d I J T [MOD modulus d] ↔
      p/2 ≡ addr d i j t [MOD modulus d] := by
    rw [show (p+2)/2 = p/2+1 by omega]
    exact ⟨fun h => Nat.ModEq.add_right_cancel' 1 (h.trans he.symm),
      fun h => (h.add_right 1).trans he⟩
  simp only [mark, ← addr_iff hi hj ht, ← addr_iff hI hJ hT, hh]

theorem transport {n d i j t I J T : ℕ}
    (hi : i < d) (hj : j < d) (ht : t < 4)
    (hI : I < d) (hJ : J < d) (hT : T < 4)
    (he : addr d i j t + 1 ≡ addr d I J T [MOD modulus d]) :
    weighted (n+2) (mark d I J T) - weighted n (mark d i j t) =
      ∑ p ∈ range n, mark d i j t p * dprime p * prime3 (n-p) := by
  rw [shift_first,weighted_range n n _ (by omega),← sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  rw [mark_next hi hj ht hI hJ hT he]
  unfold dprime
  ring

theorem carry_cases {d i j t : ℕ} (hi : i < d) (hj : j < d) (ht : t < 4) :
    (j+1 < d ∧ addr d i j t + 1 = addr d i (j+1) t) ∨
    (j+1 = d ∧ i+1 < d ∧ addr d i j t + 1 = addr d (i+1) 0 t) ∨
    (j+1 = d ∧ i+1 = d ∧ t+1 < 4 ∧ addr d i j t + 1 = addr d 0 0 (t+1)) ∨
    (j+1 = d ∧ i+1 = d ∧ t=3 ∧ addr d i j t + 1 = modulus d) := by
  by_cases hj' : j+1 < d
  · exact Or.inl ⟨hj',by unfold addr; ring⟩
  have hjd : j+1=d := by omega
  by_cases hi' : i+1 < d
  · right; left
    refine ⟨hjd,hi',?_⟩
    unfold addr
    linear_combination hjd
  have hid : i+1=d := by omega
  right; right
  by_cases ht' : t+1 < 4
  · left
    refine ⟨hjd,hid,ht',?_⟩
    unfold addr
    linear_combination hjd + d*hid
  · right
    have h3 : t=3 := by omega
    refine ⟨hjd,hid,h3,?_⟩
    subst t
    unfold addr modulus
    linear_combination hjd + d*hid

theorem grid_change (n i j t : ℕ) :
    raw (n+2) i j t - raw n i j t =
      drift n (mark (size n) i j t) +
      weighted (n+2) (fun p => mark (size (n+2)) i j t p - mark (size n) i j t p) := by
  rw [← mark_sum,← mark_sum,← shift_second]
  unfold weighted
  rw [sum_sub_distrib]
  ring

end
end GN55
#print axioms GN55.transport
#print axioms GN55.carry_cases
#print axioms GN55.grid_change

namespace GN55
open Finset
noncomputable section

theorem prime3_res {p : ℕ} (hp : Nat.Prime p) (h : p ≠ 3) : p % 3 ≠ 0 :=
  fun hz => h ((hp.dvd_iff_eq (by decide : (3:ℕ) ≠ 1)).mp (Nat.dvd_of_mod_eq_zero hz))

theorem overlap_iff {n p : ℕ} (hn : n%3 = 2) (hp : p ∈ good n) :
    p ∈ good (n+2) ↔ n-p = 3 ∨ (p=3 ∧ (n-1).Prime) := by
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := (good_iff n p).mp hp
  rw [good_iff]
  constructor
  · rintro ⟨_,_,h₅⟩
    by_cases hq : n-p=3
    · exact Or.inl hq
    have hq₁ := prime3_res h₄ hq
    have hq₂ := prime3_res h₅ (by omega)
    have he : p = 3 := by
      by_contra h
      have := prime3_res h₂ h
      omega
    exact Or.inr ⟨he,by rwa [← show n+2-p=n-1 by omega]⟩
  · intro h
    refine ⟨⟨h₁,h₂⟩,by omega,?_⟩
    rcases h with h | ⟨h,h'⟩
    · rw [show n+2-p=5 by omega]; decide
    · rwa [show n+2-p=n-1 by omega]

theorem overlap_bound {n : ℕ} (hn : n%3=2) :
    (good n ∩ good (n+2)).card ≤ 2 := by
  have hsub : good n ∩ good (n+2) ⊆ ({3,n-3} : Finset ℕ) := by
    intro p hp
    obtain ⟨h,h'⟩ := mem_inter.mp hp
    have hh := (overlap_iff hn h).mp h'
    simp only [mem_insert,mem_singleton]
    omega
  exact (card_le_card hsub).trans (by
    by_cases h : n-3=3
    · simp [h]
    · simp [Ne.symm h])

def core (n : ℕ) := (good n).filter fun p => p ≠ 3 ∧ n-p ≠ 3

theorem core_res {n p : ℕ} (hp : p ∈ core n) :
    (n%3 = 2 → p%3=1) ∧ (n%3 = 1 → p%3=2) := by
  obtain ⟨h,hp',hq'⟩ := mem_filter.mp hp
  obtain ⟨⟨_,h₂⟩,h₃,h₄⟩ := (good_iff n p).mp h
  have := prime3_res h₂ hp'
  have hq := prime3_res h₄ hq'
  omega

def pieces (n : ℕ) (J : ℕ → Prop) [DecidablePred J] := (core n).filter J
def residueMass (n a : ℕ) (J : ℕ → Prop) [DecidablePred J] : ℤ :=
  (((pieces n J).filter fun p => p%3=a).card : ℤ)

theorem variation {n : ℕ} (hn : n%3=2) (J : ℕ → Prop) [DecidablePred J] :
    |residueMass (n+2) 1 J - residueMass n 1 J| +
    |residueMass (n+2) 2 J - residueMass n 2 J| =
      ((pieces n J).card : ℤ) + (pieces (n+2) J).card := by
  have h1 (p : ℕ) (hp : p ∈ pieces n J) : p%3=1 :=
    (core_res (mem_filter.mp hp).1).1 hn
  have h2 (p : ℕ) (hp : p ∈ pieces (n+2) J) : p%3=2 :=
    (core_res (mem_filter.mp hp).1).2 (by omega)
  have e1 : (pieces n J).filter (fun p => p%3=1) = pieces n J := filter_true_of_mem h1
  have e2 : (pieces (n+2) J).filter (fun p => p%3=2) = pieces (n+2) J := filter_true_of_mem h2
  have z1 : (pieces n J).filter (fun p => p%3=2) = ∅ :=
    filter_false_of_mem fun p hp => by have := h1 p hp; omega
  have z2 : (pieces (n+2) J).filter (fun p => p%3=1) = ∅ :=
    filter_false_of_mem fun p hp => by have := h2 p hp; omega
  simp [residueMass,e1,e2,z1,z2]
end
end GN55
#print axioms GN55.overlap_iff
#print axioms GN55.overlap_bound
#print axioms GN55.variation

namespace GN55
open Finset
noncomputable section

def force (f : ℕ → ℤ) (p : ℕ) := f p * prime3 p
def corr (S : Finset ℕ) (p q : ℕ) : ℤ :=
  ∑ n ∈ S, dprime (n-p) * dprime (n-q)
def changeEnergy (S : Finset ℕ) (f : ℕ → ℤ) : ℤ :=
  ∑ n ∈ S, (weighted (n+2) f - weighted n f)^2

theorem pad_drift {n N : ℕ} (h : n ≤ N) (f : ℕ → ℤ) :
    drift n f = ∑ p ∈ range N, force f p * dprime (n-p) := by
  apply sum_subset (range_mono h)
  intro p _ hp
  have he : n-p=0 := by simp only [mem_range] at hp; omega
  simp [he,dprime,prime3]

theorem energy_eq {S : Finset ℕ} {N : ℕ} (hs : ∀ n ∈ S, n ≤ N) (f : ℕ → ℤ) :
    changeEnergy S f =
      ∑ p ∈ range N, ∑ q ∈ range N, force f p * force f q * corr S p q := by
  have step (n : ℕ) (hn : n ∈ S) :
      (weighted (n+2) f - weighted n f)^2 =
      ∑ p ∈ range N, ∑ q ∈ range N, force f p * force f q *
        (dprime (n-p) * dprime (n-q)) := by
    rw [shift_second,pad_drift (hs n hn),sq,sum_mul]
    apply sum_congr rfl
    intro p _
    rw [mul_sum]
    apply sum_congr rfl
    intro q _
    ring
  unfold changeEnergy
  rw [sum_congr rfl step,sum_comm]
  apply sum_congr rfl
  intro p _
  rw [sum_comm]
  simp only [corr,mul_sum]

def twinDegree (S : Finset ℕ) (p : ℕ) :=
  ∑ n ∈ S, prime3 (n-p) * prime3 (n-p+2)

theorem corr_diag (S : Finset ℕ) (p : ℕ) :
    corr S p p = (∑ n ∈ S, (prime3 (n-p) + prime3 (n-p+2))) - 2*twinDegree S p := by
  rw [corr,twinDegree,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro n _
  unfold dprime prime3
  split_ifs <;> norm_num

def pairDiff (S : Finset ℕ) (p q : ℕ) (a b : ℕ) :=
  ∑ n ∈ S, prime3 (n-p+a) * prime3 (n-q+b)

theorem corr_four (S : Finset ℕ) (p q : ℕ) :
    corr S p q =
      pairDiff S p q 2 2 + pairDiff S p q 0 0 - pairDiff S p q 2 0 - pairDiff S p q 0 2 := by
  unfold corr pairDiff
  rw [← sum_add_distrib,← sum_sub_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro n _
  simp only [dprime,Nat.add_zero]
  ring

theorem loss_bound (S : Finset ℕ) (f : ℕ → ℤ) (H : ℤ) (hH : 0 ≤ H) :
    (((S.filter fun n => weighted (n+2) f = 0 ∧ H ≤ weighted n f).card : ℤ) * H^2) ≤
      changeEnergy S f := by
  let E := S.filter fun n => weighted (n+2) f = 0 ∧ H ≤ weighted n f
  let g := fun n => (weighted (n+2) f - weighted n f)^2
  change (E.card : ℤ)*H^2 ≤ ∑ n ∈ S, g n
  calc
    _ = ∑ _ ∈ E, H^2 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ n ∈ E, g n := by
      apply sum_le_sum
      intro n hn
      obtain ⟨_,hz,hh⟩ := mem_filter.mp hn
      unfold g
      rw [hz,zero_sub,neg_sq]
      exact pow_le_pow_left₀ hH hh _
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
end
end GN55
#print axioms GN55.energy_eq
#print axioms GN55.corr_diag
#print axioms GN55.corr_four
#print axioms GN55.loss_bound

namespace GN55
open Finset
noncomputable section

def width (n : ℕ) := size n * size n
theorem width_pos (n : ℕ) : 0 < width n := by unfold width size; positivity
def phase (n : ℕ) := (n/2-1) % (width n * 4)

theorem hidden_sum {x y D : ℕ} (hd : 0 < D) (hx : x/D%4=3) (hy : y/D%4=3) :
    (x+y)%(D*4) = 2*D+x%D+y%D := by
  have hx' := Nat.mod_add_div (x/D) 4
  have hy' := Nat.mod_add_div (y/D) 4
  rw [hx] at hx'
  rw [hy] at hy'
  have he : x+y = 2*D+x%D+y%D + D*4*(x/D/4+y/D/4+1) := by
    linear_combination -(Nat.mod_add_div x D) - (Nat.mod_add_div y D) - D*hx' - D*hy'
  rw [he,Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (by have := Nat.mod_lt x hd; have := Nat.mod_lt y hd; omega)

theorem hidden_location {n p : ℕ} (hp : p ∈ good n)
    (h1 : p ∉ visible n) (h2 : n-p ∉ visible n) :
    phase n = 2*width n + (p/2)%width n + ((n-p)/2)%width n := by
  obtain ⟨hq,_,he⟩ := good_pair hp
  have hb : 3 ≤ p/2/size n/size n%4 := le_of_not_gt fun h => h1 (mem_filter.mpr ⟨hp,h⟩)
  have hc : 3 ≤ (n-p)/2/size n/size n%4 := le_of_not_gt fun h => h2 (mem_filter.mpr ⟨hq,h⟩)
  rw [Nat.div_div_eq_div_mul (p/2) (size n) (size n)] at hb
  rw [Nat.div_div_eq_div_mul ((n-p)/2) (size n) (size n)] at hc
  rw [phase,← he]
  apply hidden_sum (width_pos n) <;> unfold width <;> omega

def safe (n : ℕ) := phase n < 2*width n ∨ phase n + 1 = 4*width n

theorem visible_or_swap {n p : ℕ} (hs : safe n) (hp : p ∈ good n) :
    p ∈ visible n ∨ n-p ∈ visible n := by
  by_contra! hb
  have he := hidden_location hp hb.1 hb.2
  have := Nat.mod_lt (p/2) (width_pos n)
  have := Nat.mod_lt ((n-p)/2) (width_pos n)
  unfold safe at hs
  omega

theorem at_least_half {n : ℕ} (hs : safe n) :
    (good n).card ≤ 2*(visible n).card := by
  have sub : good n ⊆ visible n ∪ (visible n).image (n-·) := by
    intro p hp
    exact mem_union.mpr ((visible_or_swap hs hp).imp_right fun h =>
      mem_image.mpr ⟨n-p,h,(good_pair hp).2.1⟩)
  have hh := (card_le_card sub).trans (card_union_le _ _)
  have hi : ((visible n).image (n-·)).card ≤ (visible n).card := card_image_le
  omega

theorem visible_iff_goldbach {n : ℕ} (hn : 65536 ≤ n) (he : Even n) (hs : safe n) :
    (visible n).Nonempty ↔ ∃ p q, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n := by
  constructor
  · rintro ⟨p,hp⟩
    have hh := (good_iff n p).mp (mem_filter.mp hp).1
    exact ⟨p,n-p,hh.1.2,hh.2.2,by have := hh.2.1; omega⟩
  · rintro ⟨p,q,hp,hq,h⟩
    have h1 : 3 ≤ p := by
      by_contra! hx
      have := hp.two_le
      have ho := hq.odd_of_ne_two (by omega)
      obtain ⟨a,ha⟩ := ho
      obtain ⟨b,hb⟩ := he
      omega
    have h2 : 3 ≤ q := by
      by_contra! hx
      have := hq.two_le
      obtain ⟨a,ha⟩ := hp.odd_of_ne_two (by omega)
      obtain ⟨b,hb⟩ := he
      omega
    have hp' : p ∈ good n := by
      rw [good_iff,show n-p=q by omega]
      exact ⟨⟨h1,hp⟩,h2,hq⟩
    rcases visible_or_swap hs hp' with hv | hv
    · exact ⟨_,hv⟩
    · exact ⟨_,hv⟩
end
end GN55
#print axioms GN55.hidden_location
#print axioms GN55.at_least_half
#print axioms GN55.visible_iff_goldbach

namespace GN55
open Matrix Finset
noncomputable section
variable {ι : Type} [Fintype ι]

def frobSq (M : Matrix ι ι ℝ) := ∑ i, M i ⬝ᵥ M i

theorem dot_pos {x : ι → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ x := by
  exact lt_of_le_of_ne (sum_nonneg fun _ _ => mul_self_nonneg _) fun h =>
    hx (dotProduct_self_eq_zero.mp h.symm)

theorem unit_kernel (M : Matrix ι ι ℝ) (h : M.rank + 2 ≤ Fintype.card ι)
    (f : (ι → ℝ) →ₗ[ℝ] ℝ) :
    ∃ x, M *ᵥ x = 0 ∧ f x = 0 ∧ x ⬝ᵥ x = 1 := by
  obtain ⟨u,hu,hf,hne⟩ := pin M h f
  have hp := dot_pos hne
  let w := (Real.sqrt (u ⬝ᵥ u))⁻¹
  refine ⟨w • u,by rw [mulVec_smul,hu,smul_zero],by rw [map_smul,hf,smul_zero],?_⟩
  rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,← sq]
  unfold w
  rw [inv_pow,Real.sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']

theorem ortho_pair (M : Matrix ι ι ℝ) (h : M.rank + 2 ≤ Fintype.card ι) :
    ∃ x y, M *ᵥ x = 0 ∧ M *ᵥ y = 0 ∧ x ⬝ᵥ x = 1 ∧ y ⬝ᵥ y = 1 ∧ x ⬝ᵥ y = 0 := by
  obtain ⟨x,hx,_,hxx⟩ := unit_kernel M h 0
  let f : (ι → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun y => x ⬝ᵥ y
      map_add' := fun _ _ => dotProduct_add _ _ _
      map_smul' := fun _ _ => dotProduct_smul _ _ _ }
  obtain ⟨y,hy,hxy,hyy⟩ := unit_kernel M h f
  exact ⟨x,y,hx,hy,hxx,hyy,hxy⟩

theorem bessel2 (x y z : ι → ℝ)
    (hxx : x ⬝ᵥ x = 1) (hyy : y ⬝ᵥ y = 1) (hxy : x ⬝ᵥ y = 0) :
    (z ⬝ᵥ x)^2 + (z ⬝ᵥ y)^2 ≤ z ⬝ᵥ z := by
  let w := z - (z ⬝ᵥ x) • x - (z ⬝ᵥ y) • y
  have hh : 0 ≤ w ⬝ᵥ w := sum_nonneg fun _ _ => mul_self_nonneg _
  have hyx : y ⬝ᵥ x = 0 := by rw [dotProduct_comm,hxy]
  unfold w at hh
  simp only [sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,hxx,hyy,hxy,hyx,dotProduct_comm x z,dotProduct_comm y z] at hh
  nlinarith

theorem two_cost (M E : Matrix ι ι ℝ) (h : M.rank + 2 ≤ Fintype.card ι)
    (hf : ∀ x, M *ᵥ x = 0 → E *ᵥ x = x) : 2 ≤ frobSq E := by
  obtain ⟨x,y,hx,hy,hxx,hyy,hxy⟩ := ortho_pair M h
  have hi (i : ι) : x i * x i + y i * y i ≤ E i ⬝ᵥ E i := by
    have hu : E i ⬝ᵥ x = x i := congrFun (hf x hx) i
    have hv : E i ⬝ᵥ y = y i := congrFun (hf y hy) i
    simpa only [hu,hv,sq] using bessel2 x y (E i) hxx hyy hxy
  have hh := sum_le_sum (s := univ) fun i _ => hi i
  rw [sum_add_distrib,← dotProduct,← dotProduct,hxx,hyy] at hh
  exact le_trans (by norm_num : (2:ℝ) ≤ 1+1) hh

theorem predictor_cost [DecidableEq ι] (M U : Matrix ι ι ℝ)
    (h : M.rank + 2 ≤ Fintype.card ι) : 2 ≤ frobSq (1 - U*M) := by
  apply two_cost M _ h
  intro x hx
  rw [sub_mulVec,one_mulVec,← mulVec_mulVec,hx,mulVec_zero,sub_zero]
end
end GN55
#print axioms GN55.predictor_cost

namespace GN55
open Matrix Finset
noncomputable section
variable {ι : Type} [Fintype ι]

def squares (A : Matrix ι ι ℤ) : ℤ := ∑ i, ∑ j, (A i j)^2
theorem cost_scaled (M E : Matrix ι ι ℝ) (b : ℝ) (h : M.rank + 2 ≤ Fintype.card ι)
    (hf : ∀ x, M *ᵥ x = 0 → E *ᵥ x = b • x) : 2*b^2 ≤ frobSq E := by
  obtain ⟨x,y,hx,hy,hxx,hyy,hxy⟩ := ortho_pair M h
  have hi (i : ι) : b^2*(x i*x i + y i*y i) ≤ E i ⬝ᵥ E i := by
    have hu : E i ⬝ᵥ x = b*x i := congrFun (hf x hx) i
    have hv : E i ⬝ᵥ y = b*y i := congrFun (hf y hy) i
    have hh := bessel2 x y (E i) hxx hyy hxy
    rw [hu,hv] at hh
    convert hh using 1
    ring
  have hh := sum_le_sum (s := univ) fun i _ => hi i
  rw [← mul_sum,sum_add_distrib,← dotProduct,← dotProduct,hxx,hyy] at hh
  exact le_trans (by ring_nf; exact le_rfl : 2*b^2 ≤ b^2*(1+1)) hh

def realM (M : Matrix ι ι ℤ) := M.map (Int.castRingHom ℝ)

theorem integer_cost [DecidableEq ι] (M U : Matrix ι ι ℤ) (b : ℤ)
    (h : (realM M).rank + 2 ≤ Fintype.card ι) :
    2*b^2 ≤ squares (b • (1 : Matrix ι ι ℤ) - U*M) := by
  have hh : 2*(b:ℝ)^2 ≤ frobSq ((b:ℝ) • (1 : Matrix ι ι ℝ) - realM U * realM M) := by
    apply cost_scaled _ _ _ h
    intro x hx
    rw [sub_mulVec,smul_mulVec,one_mulVec,← mulVec_mulVec,hx,mulVec_zero,sub_zero]
  have he : ((b:ℝ) • (1 : Matrix ι ι ℝ) - realM U * realM M) =
      realM (b • (1 : Matrix ι ι ℤ) - U*M) := by
    ext i j
    simp only [realM,Matrix.map_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
      Matrix.mul_apply,Matrix.one_apply,Int.coe_castRingHom,Int.cast_sub,Int.cast_mul,Int.cast_sum]
    split_ifs <;> simp
  rw [he] at hh
  simp only [frobSq,realM,dotProduct,Matrix.map_apply,Int.coe_castRingHom] at hh
  unfold squares
  simp only [sq] at *
  exact_mod_cast hh

theorem diff_cost [DecidableEq ι] (M A : Matrix ι ι ℤ) (a b : ℤ)
    (h : (realM M).rank + 2 ≤ Fintype.card ι) :
    2*(a*A.det)^2 ≤ squares (A.adjugate * (a • A - b • M)) := by
  have hh := integer_cost M (b • A.adjugate) (a*A.det) h
  rw [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_smul,adjugate_mul,smul_smul]
  rwa [Matrix.smul_mul] at hh

def assembled (d : ℕ) (g : ℕ → ℕ → ℕ → ℤ) : Matrix (Ix d) (Ix d) ℤ :=
  Matrix.of fun i j =>
    let x := g i.2 j.2 0
    let y := g i.2 j.2 1
    let z := g i.2 j.2 2
    !![0,z,-y; -z,0,x; y,-x,0] i.1 j.1

def before (n : ℕ) := assembled (size (n+2)) (fun i j t =>
  weighted n (mark (size (n+2)) i j t))
def jump (n : ℕ) := assembled (size (n+2)) (fun i j t =>
  drift n (mark (size (n+2)) i j t))

theorem shifted_matrix (n : ℕ) : integerBlock (n+2) = before n + jump n := by
  have he (i j t : ℕ) : drift n (mark (size (n+2)) i j t) =
      raw (n+2) i j t - weighted n (mark (size (n+2)) i j t) := by
    rw [← shift_second,mark_sum]
  ext ⟨a,i⟩ ⟨b,j⟩
  fin_cases a <;> fin_cases b <;> simp [integerBlock,before,jump,assembled,he] <;> ring

theorem adjacent_cost (n : ℕ) (a b : ℤ) (h : ¬ witness (n+2)) :
    let A := before n
    2*(a*A.det)^2 ≤ squares (A.adjugate * ((a-b) • A - b • jump n)) := by
  intro A
  have hr : (realM (integerBlock (n+2))).rank + 2 ≤ Fintype.card (Ix (size (n+2))) :=
    by simpa [realM,Ix] using noWitness h ℝ
  have hh := diff_cost _ A a b hr
  rw [shifted_matrix,smul_add,← sub_sub,← sub_smul] at hh
  exact hh
end
end GN55
#print axioms GN55.integer_cost
#print axioms GN55.shifted_matrix
#print axioms GN55.adjacent_cost

namespace GN55
open Finset
noncomputable section

def label (n p : ℕ) := p/2 % modulus (size n)
def spacing (n : ℕ) := 3*(2*modulus (size n))
def capacity (n : ℕ) := n / spacing n + 1

theorem label_residue {n p q : ℕ} (hn : p%3=q%3) (hp : p ∈ core n) (hq : q ∈ core n)
    (he : label n p = label n q) : p ≡ q [MOD spacing n] := by
  have hc : Nat.Coprime 3 (size n) := (by decide : Nat.Coprime 3 2).pow_right _
  have hm : Nat.Coprime 3 (2*modulus (size n)) := by
    unfold modulus
    exact (by decide : Nat.Coprime 3 2).mul_right (hc.mul_right (hc.mul_right (by decide)))
  refine (Nat.modEq_and_modEq_iff_modEq_mul hm).mp ?_
  constructor
  · exact hn
  · have ho (x : ℕ) (hx : x ∈ core n) : 2*(x/2)+1=x := by
      have hh := ((good_iff n x).mp (mem_filter.mp hx).1).1
      obtain ⟨k,hk⟩ := hh.2.odd_of_ne_two (by have := hh.1; omega)
      omega
    have h0 : p/2 ≡ q/2 [MOD modulus (size n)] := he
    simpa only [ho p hp,ho q hq] using (h0.mul_left' 2).add_right 1

theorem same_label {n p q : ℕ} (hn : n%3 ≠ 0) (hp : p ∈ core n) (hq : q ∈ core n)
    (he : label n p = label n q) : p ≡ q [MOD spacing n] := by
  have h1 := core_res hp
  have h2 := core_res hq
  exact label_residue (by omega) hp hq he

theorem constant_cap {n : ℕ} (s : Finset ℕ) (hs : s ⊆ core n) 
    (hr : ∀ p ∈ s, ∀ q ∈ s, p%3=q%3) (u : ℕ) :
    (s.filter (fun p => label n p = u)).card ≤ capacity n := by
  rw [← card_range (capacity n)]
  apply card_le_card_of_injOn (fun p => p / spacing n)
  · intro p hp
    have hg := (mem_filter.mp (hs (mem_filter.mp hp).1)).1
    have hh := ((good_iff n p).mp hg).2.1
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
  · intro p hp q hq he
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hp
    obtain ⟨h₃,h₄⟩ := mem_filter.mp hq
    have hm : p%spacing n=q%spacing n :=
      label_residue (hr p h₁ q h₃) (hs h₁) (hs h₃) (h₂.trans h₄.symm)
    change p/spacing n=q/spacing n at he
    have h := Nat.mod_add_div p (spacing n)
    rw [hm,he,Nat.mod_add_div] at h
    exact h.symm

theorem label_cap {n : ℕ} (hn : n%3 ≠ 0) (s : Finset ℕ) (hs : s ⊆ core n) (u : ℕ) :
    (s.filter (fun p => label n p = u)).card ≤ capacity n := by
  apply constant_cap s hs _ u
  intro p hp q hq
  have h1 := core_res (hs hp)
  have h2 := core_res (hs hq)
  omega

theorem concentration {n : ℕ} (hn : n%3 ≠ 0) (s : Finset ℕ) (hs : s ⊆ core n) :
    (∑ u ∈ s.image (label n), ((s.filter (fun p => label n p = u)).card)^2) ≤
      capacity n * s.card ∧ s.card ≤ (s.image (label n)).card * capacity n := by
  have he := card_eq_sum_card_image (f := label n) (s := s)
  constructor
  · conv_rhs => rw [he,mul_sum]
    apply sum_le_sum
    intro u _
    rw [sq]
    exact Nat.mul_le_mul_right _ (label_cap hn s hs u)
  · conv_lhs => rw [he]
    simpa only [sum_const,smul_eq_mul,Nat.cast_id,nsmul_eq_mul] using sum_le_sum
      (s := s.image (label n)) (fun u _ => label_cap hn s hs u)
end
end GN55
#print axioms GN55.same_label
#print axioms GN55.concentration

namespace GN55
open Finset
noncomputable section

def lost (n : ℕ) := (good n).filter (fun p => p ∉ visible n ∧ n-p ∉ visible n)
def windows (n : ℕ) := Ico (phase n + 1 - 3*width n) (min (width n) (phase n + 1 - 2*width n))
def classes (n : ℕ) := if n%3 = 0 then 2 else 1

theorem hidden_label {n p : ℕ} (hp : p ∈ good n) (hv : p ∉ visible n) :
    label n p = (p/2)%width n + 3*width n ∧ p ≠ 3 := by
  have hb : 3 ≤ p/2/size n/size n%4 := le_of_not_gt fun h => hv (mem_filter.mpr ⟨hp,h⟩)
  rw [Nat.div_div_eq_div_mul (p/2) (size n) (size n)] at hb
  change 3 ≤ p/2/width n%4 at hb
  have ht : p/2/width n%4 = 3 := by omega
  have hx : p/2/width n ≥ 3 := hb.trans (Nat.mod_le _ _)
  have hw := width_pos n
  constructor
  · have he := Nat.mod_add_div (p/2/width n) 4
    rw [ht] at he
    have hi : p/2 = p/2%width n + 3*width n + width n*4*(p/2/width n/4) := by
      linear_combination -(Nat.mod_add_div (p/2) (width n)) - width n*he
    have hh : modulus (size n) = width n * 4 := by unfold modulus width; ring
    unfold label
    rw [hh]
    conv_lhs => rw [hi,Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by have := Nat.mod_lt (p/2) hw; omega)
  · have := Nat.div_le_self (p/2) (width n)
    omega

theorem lost_core (n : ℕ) : lost n ⊆ core n := by
  intro p hp
  obtain ⟨hg,hv,hv'⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hg,(hidden_label hg hv).2,(hidden_label (good_pair hg).1 hv').2⟩

theorem lost_labels (n : ℕ) :
    ((lost n).image (label n)).card ≤ (windows n).card := by
  have hs : (lost n).image (label n) ⊆ (windows n).image (· + 3*width n) := by
    intro u hu
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
    obtain ⟨hg,hv,hv'⟩ := mem_filter.mp hp
    refine mem_image.mpr ⟨p/2%width n,?_,(hidden_label hg hv).1.symm⟩
    have he := hidden_location hg hv hv'
    have := Nat.mod_lt (p/2) (width_pos n)
    have := Nat.mod_lt ((n-p)/2) (width_pos n)
    rw [windows,mem_Ico]
    omega
  exact (card_le_card hs).trans card_image_le

theorem full_cap {n : ℕ} (s : Finset ℕ) (hs : s ⊆ core n) (u : ℕ) :
    (s.filter (fun p => label n p = u)).card ≤ classes n * capacity n := by
  unfold classes
  split_ifs with hn
  · let setR := fun r => (s.filter fun p => p%3=r).filter fun p => label n p = u
    have hr (r : ℕ) : (setR r).card ≤ capacity n := by
      apply constant_cap _ (Subset.trans (filter_subset _ _) hs) _ u
      intro p hp q hq
      exact (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
    have hsub : (s.filter fun p => label n p = u) ⊆ setR 1 ∪ setR 2 := by
      intro p hp
      obtain ⟨hp,he⟩ := mem_filter.mp hp
      obtain ⟨hg,hne,_⟩ := mem_filter.mp (hs hp)
      have := prime3_res ((good_iff n p).mp hg).1.2 hne
      simp only [mem_union,setR,mem_filter,he,hp,true_and,and_true]
      omega
    have hh := (card_le_card hsub).trans (card_union_le _ _)
    have := hr 1
    have := hr 2
    omega
  · rw [one_mul]
    exact label_cap hn s hs u

theorem leakage (n : ℕ) :
    (good n).card ≤ 2 * (visible n).card + (windows n).card * (classes n * capacity n) := by
  have sub : good n ⊆ (visible n ∪ (visible n).image (n-·)) ∪ lost n := by
    intro p hp
    by_cases hv : p ∈ visible n
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl hv)))
    by_cases hv' : n-p ∈ visible n
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_image.mpr
        ⟨n-p,hv',(good_pair hp).2.1⟩))))
    exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hp,hv,hv'⟩))
  refine ((card_le_card sub).trans (card_union_le _ _)).trans (Nat.add_le_add ?_ ?_)
  · have hh := card_union_le (visible n) ((visible n).image (n-·))
    have hi : ((visible n).image (n-·)).card ≤ (visible n).card := card_image_le
    omega
  · apply le_trans _ (Nat.mul_le_mul_right _ (lost_labels n))
    conv_lhs => rw [card_eq_sum_card_image (f := label n)]
    simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using sum_le_sum
      (s := (lost n).image (label n)) (fun u _ => full_cap _ (lost_core n) u)
end
end GN55
#print axioms GN55.lost_labels
#print axioms GN55.full_cap
#print axioms GN55.leakage

namespace GN55
open Finset Matrix
noncomputable section
variable {ι : Type} [Fintype ι]

theorem squares_nn (A : Matrix ι ι ℤ) : 0 ≤ squares A :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem squares_mul (A B : Matrix ι ι ℤ) :
    squares (A*B) ≤ squares A * squares B := by
  unfold squares
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  conv_rhs => rw [sum_comm (f := fun k j => B k j ^ 2),mul_sum]
  apply sum_le_sum
  intro j _
  rw [Matrix.mul_apply]
  exact sum_mul_sq_le_sq_mul_sq univ (A i) (fun k => B k j)

theorem squares_assembled (d : ℕ) (g : ℕ → ℕ → ℕ → ℤ) :
    squares (assembled d g) =
      2 * ∑ i : Fin d, ∑ j : Fin d, ∑ t : Fin 3, (g i j t)^2 := by
  unfold squares Ix
  rw [Fintype.sum_prod_type,sum_comm,mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [Fintype.sum_prod_type]
  rw [mul_sum]
  simp only [Fin.sum_univ_three,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  simp [assembled]
  ring

def cellEnergy (S : Finset ℕ) (d : ℕ) :=
  ∑ i : Fin d, ∑ j : Fin d, ∑ t : Fin 3, changeEnergy S (mark d i j t)

theorem jump_energy {S : Finset ℕ} {d : ℕ} (hd : ∀ n ∈ S, size (n+2) = d) :
    (∑ n ∈ S, squares (jump n)) = 2 * cellEnergy S d := by
  simp only [jump,squares_assembled]
  rw [← mul_sum]
  congr 1
  have he (n : ℕ) (hn : n ∈ S) :
      (∑ i : Fin (size (n+2)), ∑ j : Fin (size (n+2)), ∑ t : Fin 3,
        (drift n (mark (size (n+2)) i j t))^2) =
      ∑ i : Fin d, ∑ j : Fin d, ∑ t : Fin 3, (drift n (mark d i j t))^2 :=
    by rw [hd n hn]
  rw [sum_congr rfl he,sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  simp only [changeEnergy,shift_second]

theorem scarcity {S E : Finset ℕ} {d : ℕ} {H L : ℤ}
    (hd : ∀ n ∈ S, size (n+2) = d) (hp : 0 ≤ H) (hl : 0 ≤ L) (hsub : E ⊆ S)
    (hE : ∀ n ∈ E, ¬ witness (n+2) ∧ H * squares (before n).adjugate ≤
      L * (before n).det^2 ∧ (before n).det ≠ 0) :
    (E.card : ℤ) * H ≤ L * cellEnergy S d := by
  have hstep (n : ℕ) (hn : n ∈ E) : 2 * H ≤ L * squares (jump n) := by
    obtain ⟨hw,hc,hne⟩ := hE n hn
    have hh := adjacent_cost n 1 1 hw
    simp only [one_mul,sub_self,zero_smul,one_smul,zero_sub,Matrix.mul_neg] at hh
    have hu : 2*(before n).det^2 ≤ squares (before n).adjugate * squares (jump n) := by
      apply le_trans _ (squares_mul _ _)
      simpa only [squares,Matrix.neg_apply,neg_sq] using hh
    apply (mul_le_mul_iff_right₀ (sq_pos_of_ne_zero hne)).mp
    have hm := mul_le_mul_of_nonneg_left hu hp
    have hm' := mul_le_mul_of_nonneg_right hc (squares_nn (jump n))
    linear_combination hm + hm'
  have hh := sum_le_sum (s := E) hstep
  rw [sum_const,nsmul_eq_mul,← mul_sum] at hh
  have hsum := sum_le_sum_of_subset_of_nonneg hsub (f := fun n => squares (jump n))
    (fun n _ _ => squares_nn _)
  rw [jump_energy hd] at hsum
  have h0 := hh.trans (mul_le_mul_of_nonneg_left hsum hl)
  linarith only [h0]
end
end GN55
#print axioms GN55.squares_mul
#print axioms GN55.jump_energy
#print axioms GN55.scarcity

namespace GN55
open Matrix Finset
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem squares_expand (C : Matrix ι ι ℤ) (a b : ℤ) :
    squares (a • (1 : Matrix ι ι ℤ) - b • C) =
      (Fintype.card ι : ℤ)*a^2 - 2*a*b*C.trace + b^2*squares C := by
  have he (i j : ι) : ((a • (1 : Matrix ι ι ℤ) - b • C) i j)^2 =
      (if i=j then a^2 else 0) - (if i=j then 2*a*b*C i j else 0) + b^2*(C i j)^2 := by
    simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    split_ifs <;> ring
  simp only [squares,he,sum_add_distrib,sum_sub_distrib]
  simp [← mul_sum,Matrix.trace,Matrix.diag]

theorem low_score (M U : Matrix ι ι ℤ) (hN : 2 < Fintype.card ι)
    (h : (realM M).rank + 2 ≤ Fintype.card ι) :
    (U*M).trace^2 ≤ ((Fintype.card ι:ℤ)-2)*squares (U*M) := by
  let b := (Fintype.card ι:ℤ)-2
  have hb : 0 < b := by unfold b; omega
  have hh := integer_cost M (b • U) (U*M).trace h
  rw [Matrix.smul_mul,squares_expand] at hh
  apply (mul_le_mul_iff_right₀ hb).mp
  unfold b at *
  linear_combination hh

def scores (M U : Matrix ι ι ℤ) :=
  ((Fintype.card ι:ℤ)-2)*squares (U*M) < (U*M).trace^2

theorem high_score (n : ℕ) (U : Matrix (Ix (size (n+2))) (Ix (size (n+2))) ℤ)
    (hs : scores (before n + jump n) U) : witness (n+2) := by
  by_contra hw
  rw [← shifted_matrix] at hs
  apply (not_le_of_gt hs)
  apply low_score
  · simp only [Ix,Fintype.card_prod,Fintype.card_fin]
    have : 0 < size (n+2) := by unfold size; positivity
    omega
  · simpa [realM,Ix] using noWitness hw ℝ

theorem score_large (n : ℕ) (hn : 65536 ≤ n+2)
    (U : Matrix (Ix (size (n+2))) (Ix (size (n+2))) ℤ)
    (hs : scores (before n + jump n) U) : Large (size (n+2)) (freq (n+2)) :=
  fun _ _ _ _ hr => enough hr (size_even hn) ((witness_iff _).mp (high_score n U hs))
end
end GN55
#print axioms GN55.low_score
#print axioms GN55.score_large

namespace GN55
open Matrix Finset
noncomputable section
variable {ι : Type} [Fintype ι] {k : ℕ}

def gram (B : Matrix (Fin k) ι ℤ) := B*Bᵀ
def projectInt (B : Matrix (Fin k) ι ℤ) := Bᵀ*(gram B).adjugate*B

theorem gram_det (B : Matrix (Fin k) ι ℤ)
    (hr : (B.map (Int.castRingHom ℝ)).rank = k) : (gram B).det ≠ 0 := by
  let C := B.map (Int.castRingHom ℝ)
  have hu : IsUnit (C*Cᵀ) := by
    rw [← Matrix.mulVec_surjective_iff_isUnit,Matrix.mulVec_surjective_iff_rank_eq_card,
      rank_self_mul_transpose,Fintype.card_fin]
    exact hr
  have he : (gram B).map (Int.castRingHom ℝ) = C*Cᵀ := by
    ext i j
    simp [gram,C,Matrix.mul_apply]
  intro hz
  have hw := congrArg (Int.castRingHom ℝ) hz
  rw [RingHom.map_det,map_zero] at hw
  change ((gram B).map (Int.castRingHom ℝ)).det = 0 at hw
  rw [he] at hw
  rw [Matrix.isUnit_iff_isUnit_det] at hu
  exact hu.ne_zero hw

theorem project_trace (B : Matrix (Fin k) ι ℤ) :
    (projectInt B).trace = k * (gram B).det := by
  rw [projectInt,trace_mul_cycle,← show gram B = B*Bᵀ from rfl,
      mul_adjugate,trace_smul,trace_one,Fintype.card_fin,smul_eq_mul,mul_comm]

theorem project_orth (B H : Matrix (Fin k) ι ℤ) :
    (projectInt B)ᵀ*(Bᵀ*(gram B).adjugate*H) = (gram B).det • (Bᵀ*(gram B).adjugate*H) := by
  have ht : (projectInt B)ᵀ = projectInt B := by
    have he : (gram B)ᵀ = gram B := by rw [gram,transpose_mul,transpose_transpose]
    rw [projectInt,transpose_mul,transpose_mul,adjugate_transpose,he,transpose_transpose,
      Matrix.mul_assoc]
  let P := Bᵀ*(gram B).adjugate
  have he : B*P = (gram B).det • (1 : Matrix (Fin k) (Fin k) ℤ) := by
    rw [show P = Bᵀ*(gram B).adjugate from rfl,← Matrix.mul_assoc]
    exact mul_adjugate (gram B)
  rw [ht]
  change (P*B)*(P*H) = (gram B).det • (P*H)
  rw [← Matrix.mul_assoc,Matrix.mul_assoc P B P,he,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul]

theorem project_square (B : Matrix (Fin k) ι ℤ) :
    squares (projectInt B) = k * (gram B).det^2 := by
  have ht : (projectInt B)ᵀ = projectInt B := by
    have he : (gram B)ᵀ = gram B := by rw [gram,transpose_mul,transpose_transpose]
    rw [projectInt,transpose_mul,transpose_mul,adjugate_transpose,he,transpose_transpose,
      Matrix.mul_assoc]
  have hh : projectInt B * projectInt B = (gram B).det • projectInt B := by
    let P := Bᵀ*(gram B).adjugate
    have he : B*P = (gram B).det • (1 : Matrix (Fin k) (Fin k) ℤ) := by
      rw [show P = Bᵀ*(gram B).adjugate from rfl,← Matrix.mul_assoc]
      exact mul_adjugate (gram B)
    change (P*B)*(P*B) = (gram B).det • (P*B)
    rw [← Matrix.mul_assoc,Matrix.mul_assoc P B P,he,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul]
  have he (M : Matrix ι ι ℤ) : squares M = (M*Mᵀ).trace := by
    simp [squares,Matrix.trace,Matrix.diag,Matrix.mul_apply,sq]
  rw [he,ht,hh,trace_smul,smul_eq_mul,project_trace]
  ring

variable [DecidableEq ι]
theorem project_rows (M : Matrix ι ι ℤ) :
    ∃ U : Matrix ι ι ℤ, ∃ a : ℤ, a ≠ 0 ∧
      (U*M).trace = (realM M).rank * a ∧ squares (U*M) = (realM M).rank * a^2 ∧
      (U*M)ᵀ*U = a • U := by
  obtain ⟨r,c,hdet⟩ := maximalMinor (realM M)
  let B := M.submatrix r id
  have hr : (B.map (Int.castRingHom ℝ)).rank = (realM M).rank := by
    apply le_antisymm
    · exact rank_submatrix_le (realM M) r id
    · have hh := rank_submatrix_le (B.map (Int.castRingHom ℝ)) id c
      change ((realM M).submatrix r c).rank ≤ (B.map (Int.castRingHom ℝ)).rank at hh
      rw [Matrix.rank_of_det_ne_zero hdet,Fintype.card_fin] at hh
      exact hh
  let H := (1 : Matrix ι ι ℤ).submatrix r id
  have he : H*M = B := by
    have h := Matrix.submatrix_mul (1 : Matrix ι ι ℤ) M r id id Function.bijective_id
    rw [Matrix.one_mul,submatrix_id_id] at h
    exact h.symm
  refine ⟨Bᵀ*(gram B).adjugate*H,(gram B).det,gram_det B hr,?_⟩
  have hu : Bᵀ*(gram B).adjugate*H*M = projectInt B := by rw [Matrix.mul_assoc,he]; rfl
  rw [hu]
  exact ⟨project_trace B,project_square B,project_orth B H⟩

theorem scores_iff (M : Matrix ι ι ℤ) (hN : 2 < Fintype.card ι) :
    (∃ U, scores M U) ↔ Fintype.card ι ≤ (realM M).rank + 1 := by
  constructor
  · rintro ⟨U,hs⟩
    by_contra! hn
    exact (not_le_of_gt hs) (low_score M U hN (by omega))
  · intro h
    obtain ⟨U,a,ha,ht,hq,_⟩ := project_rows M
    refine ⟨U,?_⟩
    rw [scores,ht,hq]
    have hp : (Fintype.card ι:ℤ)-2 < (realM M).rank := by omega
    have hpos : 0 < ((realM M).rank : ℤ) := by omega
    have hh := mul_lt_mul_of_pos_right hp (mul_pos hpos (sq_pos_of_ne_zero ha))
    linear_combination hh

theorem score_witness (n : ℕ) : (∃ U, scores (before n + jump n) U) ↔ witness (n+2) := by
  rw [← shifted_matrix,scores_iff,witness_iff,certificate,realM,realBlock]
  · simp [Ix]
  · simp only [Ix,Fintype.card_prod,Fintype.card_fin]
    have : 0 < size (n+2) := by unfold size; positivity
    omega
end
end GN55
#print axioms GN55.project_rows
#print axioms GN55.scores_iff
#print axioms GN55.score_witness

namespace GN55
open Matrix Finset
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem squares_orth (X Y : Matrix ι ι ℤ) (ho : Xᵀ*Y = 0) :
    squares (X-Y) = squares X + squares Y := by
  have he (M : Matrix ι ι ℤ) : squares M = (Mᵀ*M).trace := by
    rw [trace_mul_comm]
    simp [squares,Matrix.trace,Matrix.diag,Matrix.mul_apply,sq]
  have ho' := congrArg Matrix.transpose ho
  rw [transpose_mul,transpose_transpose,transpose_zero] at ho'
  rw [he,he,he,transpose_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,ho,ho',
    sub_zero,zero_sub,sub_neg_eq_add,trace_add]

def fits (A U : Matrix ι ι ℤ) (a : ℤ) :=
  a ≠ 0 ∧ squares (a • (1 : Matrix ι ι ℤ) - U*A) ≤ a^2 ∧ (U*A)ᵀ*U = a • U

theorem fits_iff (A : Matrix ι ι ℤ) :
    (∃ U a, fits A U a) ↔ Fintype.card ι ≤ (realM A).rank + 1 := by
  constructor
  · rintro ⟨U,a,ha,hr,_⟩
    by_contra! hc
    have hh := (integer_cost A U a (by omega)).trans hr
    linarith only [hh,sq_pos_of_ne_zero ha]
  · intro hr
    obtain ⟨U,a,ha,ht,hq,ho⟩ := project_rows A
    refine ⟨U,a,ha,?_,ho⟩
    have hh := squares_expand (U*A) a 1
    rw [one_smul,ht,hq] at hh
    rw [hh]
    have hh' : (Fintype.card ι : ℤ) ≤ (realM A).rank + (1:ℤ) := by omega
    linear_combination (a^2)*hh'

theorem transfer (A J U : Matrix ι ι ℤ) (a : ℤ) (hf : fits A U a)
    (hr : (realM (A+J)).rank + 2 ≤ Fintype.card ι) :
    a^2 ≤ squares (U*J) := by
  obtain ⟨_,hc,ho⟩ := hf
  have hy : (a • (1 : Matrix ι ι ℤ) - U*A)ᵀ*(U*J) = 0 := by
    rw [← Matrix.mul_assoc,transpose_sub,transpose_smul,transpose_one,
      Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,ho,sub_self,Matrix.zero_mul]
  have hh := integer_cost (A+J) U a hr
  rw [Matrix.mul_add,← sub_sub,squares_orth _ _ hy] at hh
  linarith only [hc,hh]

theorem transfer_large {n : ℕ} (hn : 65536 ≤ n+2)
    {U : Matrix (Ix (size (n+2))) (Ix (size (n+2))) ℤ} {a : ℤ}
    (hf : fits (before n) U a) (hs : squares (U*jump n) < a^2) :
    Large (size (n+2)) (freq (n+2)) := by
  have hw : witness (n+2) := by
    by_contra hw
    apply (not_le_of_gt hs)
    apply transfer _ _ _ _ hf
    rw [← shifted_matrix]
    simpa [realM,Ix] using noWitness hw ℝ
  exact fun _ _ _ _ hr => enough hr (size_even hn) ((witness_iff _).mp hw)

theorem scarcity_general {S E : Finset ℕ} {d : ℕ} {H L : ℤ}
    (hd : ∀ n ∈ S, size (n+2) = d) (hp : 0 ≤ H) (hl : 0 ≤ L) (hsub : E ⊆ S)
    (hE : ∀ n ∈ E, ¬ witness (n+2) ∧ ∃ U a, fits (before n) U a ∧
      H * squares U ≤ L * a^2) :
    (E.card : ℤ) * H ≤ 2 * L * cellEnergy S d := by
  have hstep (n : ℕ) (hn : n ∈ E) : H ≤ L * squares (jump n) := by
    obtain ⟨hw,U,a,hf,hc⟩ := hE n hn
    have hu : a^2 ≤ squares U * squares (jump n) := by
      apply le_trans _ (squares_mul _ _)
      apply transfer _ _ _ _ hf
      rw [← shifted_matrix]
      simpa [realM,Ix] using noWitness hw ℝ
    apply (mul_le_mul_iff_right₀ (sq_pos_of_ne_zero hf.1)).mp
    have hm := mul_le_mul_of_nonneg_left hu hp
    have hm' := mul_le_mul_of_nonneg_right hc (squares_nn (jump n))
    linear_combination hm + hm'
  have hh := sum_le_sum (s := E) hstep
  rw [sum_const,nsmul_eq_mul,← mul_sum] at hh
  have hsum := sum_le_sum_of_subset_of_nonneg hsub (f := fun n => squares (jump n))
    (fun n _ _ => squares_nn _)
  rw [jump_energy hd] at hsum
  have h0 := hh.trans (mul_le_mul_of_nonneg_left hsum hl)
  linarith only [h0]
end
end GN55
#print axioms GN55.fits_iff
#print axioms GN55.transfer_large
#print axioms GN55.scarcity_general

namespace GN55
open Finset
noncomputable section

def hits (n : ℕ) (P Q : Finset ℕ) := P.filter fun p => n-p ∈ Q ∧ p ≤ n
def smallPrimeSet (P : Finset ℕ) (d : ℕ) :=
  ∀ p ∈ P, 3 ≤ p ∧ p.Prime ∧ p/2 < d*d
def oddPrimeSet (Q : Finset ℕ) := ∀ q ∈ Q, 3 ≤ q ∧ q.Prime

theorem total_hits {P Q S : Finset ℕ} (hs : ∀ p ∈ P, ∀ q ∈ Q, p+q ∈ S) :
    ∑ n ∈ S, (hits n P Q).card = P.card * Q.card := by
  rw [← card_sigma,← card_product]
  apply card_bij' (fun a _ => (a.2,a.1-a.2)) (fun b _ => ⟨b.1+b.2,b.1⟩)
  · rintro ⟨n,p⟩ ha
    have hp := (mem_filter.mp (mem_sigma.mp ha).2).2.2
    have he : p+(n-p)=n := Nat.add_sub_of_le hp
    simp only [he]
  · rintro ⟨p,q⟩ _
    simp
  · intro a ha
    obtain ⟨_,ha⟩ := mem_sigma.mp ha
    obtain ⟨hp,hq,_⟩ := mem_filter.mp ha
    exact mem_product.mpr ⟨hp,hq⟩
  · intro b hb
    obtain ⟨hp,hq⟩ := mem_product.mp hb
    exact mem_sigma.mpr ⟨hs _ hp _ hq,mem_filter.mpr ⟨hp,by simpa using hq,Nat.le_add_right _ _⟩⟩

theorem hits_good {P Q : Finset ℕ} {n : ℕ}
    (hp : smallPrimeSet P (size n)) (hq : oddPrimeSet Q) :
    hits n P Q ⊆ visible n := by
  intro p h
  obtain ⟨h₁,h₂,_⟩ := mem_filter.mp h
  obtain ⟨ha,hb,hc⟩ := hp p h₁
  refine mem_filter.mpr ⟨(good_iff n p).mpr ⟨⟨ha,hb⟩,hq _ h₂⟩,?_⟩
  rw [Nat.div_div_eq_div_mul (p/2),Nat.div_eq_of_lt hc]
  decide

theorem small_inj {P : Finset ℕ} {n : ℕ} (hp : smallPrimeSet P (size n)) :
    Set.InjOn (pos n) P := by
  have hd : 0 < size n := by unfold size; positivity
  have he (p : ℕ) (h : p ∈ P) :
      2*((pos n p).2+size n*(pos n p).1)+1 = p := by
    obtain ⟨ha,hb,hc⟩ := hp p h
    have hu : p/2/size n < size n := (Nat.div_lt_iff_lt_mul hd).mpr hc
    unfold pos
    simp only [Nat.mod_eq_of_lt hu,Nat.mod_add_div]
    obtain ⟨k,hk⟩ := hb.odd_of_ne_two (by omega)
    omega
  intro p hp' q hq' h
  exact (he p hp').symm.trans (by rw [h]; exact he q hq')

theorem hits_cells {P Q : Finset ℕ} {n : ℕ}
    (hp : smallPrimeSet P (size n)) (hq : oddPrimeSet Q) :
    (hits n P Q).card ≤ (cells n).card := by
  rw [← card_image_of_injOn ((small_inj hp).mono
    (show (↑(hits n P Q) : Set ℕ) ⊆ P from fun _ h => (mem_filter.mp h).1))]
  exact card_le_card (image_mono (pos n) (hits_good hp hq))

theorem support_interval {P Q S : Finset ℕ} {d : ℕ}
    (hd : ∀ n ∈ S, size n = d) (hp : smallPrimeSet P d) (hq : oddPrimeSet Q)
    (hs : ∀ p ∈ P, ∀ q ∈ Q, p+q ∈ S) :
    P.card * Q.card ≤ ∑ n ∈ S, (cells n).card := by
  rw [← total_hits hs]
  exact sum_le_sum fun n hn => hits_cells (by rwa [hd n hn]) hq

theorem rich_interval {P Q S : Finset ℕ} {d : ℕ}
    (hd : ∀ n ∈ S, size n = d) (hp : smallPrimeSet P d) (hq : oddPrimeSet Q)
    (hs : ∀ p ∈ P, ∀ q ∈ Q, p+q ∈ S) (k : ℕ) :
    P.card * Q.card ≤ S.card*k +
      (S.filter fun n => k < (cells n).card).card*(P.card-k) := by
  rw [← total_hits hs]
  have hh : ∀ n ∈ S, (hits n P Q).card ≤
      k + if k < (cells n).card then P.card-k else 0 := by
    intro n hn
    have h1 : (hits n P Q).card ≤ (cells n).card := hits_cells (by rwa [hd n hn]) hq
    have h2 : (hits n P Q).card ≤ P.card := card_le_card (filter_subset _ _)
    split_ifs <;> omega
  simpa only [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id] using sum_le_sum hh
end
end GN55
#print axioms GN55.total_hits
#print axioms GN55.support_interval
#print axioms GN55.rich_interval

namespace GN55
open Finset
noncomputable section

def lowerEdge (d : ℕ) := 2^(2*d)
def upperRef (d : ℕ) := 2^(3*d)
def window5 (d : ℕ) := (Ioc (lowerEdge d) (lowerEdge d + upperRef d)).filter Even
def heads (d : ℕ) := (Nat.primesLE (2*(d*d))).erase 2
def tails (d : ℕ) := Nat.primesLE (upperRef d) \ Nat.primesLE (lowerEdge d)

theorem pi_power {k : ℕ} (hk : 2 ≤ k) :
    2^k ≤ (Nat.primesLE (2^k)).card * k := by
  have hh : 4 ≤ (2:ℕ)^k := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hk
  have h := Chebyshev.pi_ge_of_four_le hh
  rw [div_le_iff₀ (Real.log_pos (by exact_mod_cast (by omega : 1 < (2:ℕ)^k)))] at h
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,← mul_assoc] at h
  have hv := (mul_le_mul_iff_left₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mp h
  rw [Nat.primesLE_card_eq_primeCounting]
  exact_mod_cast hv

theorem head_count {j d : ℕ} (hd : d = 2^j) (hj : 3 ≤ j) :
    2*(d*d) ≤ ((heads d).card+1)*(2*j+1) := by
  have he : 2*(d*d) = 2^(2*j+1) := by rw [hd,pow_succ,two_mul j,pow_add,mul_comm]
  have ht : 2 ∈ Nat.primesLE (2*(d*d)) :=
    Nat.mem_primesLE.mpr ⟨by rw [he]; exact Nat.le_self_pow (by omega) _,Nat.prime_two⟩
  unfold heads
  rw [card_erase_add_one ht,he]
  exact pi_power (by omega)

theorem exp_margin {d : ℕ} (hd : 8 ≤ d) : 12*d ≤ 2^d := by
  induction d,hd using Nat.le_induction with
  | base => decide
  | succ d hd ih => rw [pow_succ]; omega

theorem edge_gap {d : ℕ} (hd : 8 ≤ d) : 2*(d*d) ≤ lowerEdge d := by
  rw [lowerEdge,two_mul d,pow_add]
  have h := exp_margin hd
  have h1 : 2*d ≤ 2^d := by omega
  have h2 : d ≤ 2^d := by omega
  rw [← mul_assoc]
  exact Nat.mul_le_mul h1 h2

theorem tail_count {d : ℕ} (hd : 8 ≤ d) :
    upperRef d ≤ (tails d).card * (4*d) := by
  have h := pi_power (k := 3*d) (by omega)
  change upperRef d ≤ (Nat.primesLE (upperRef d)).card * (3*d) at h
  have hl : (Nat.primesLE (lowerEdge d)).card ≤ lowerEdge d := by
    apply le_trans _ (show (Icc 1 (lowerEdge d)).card ≤ lowerEdge d by simp)
    exact card_le_card fun p hp =>
      mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hp).pos,Nat.le_of_mem_primesLE hp⟩
  have h1 : (Nat.primesLE (upperRef d)).card ≤ (tails d).card + lowerEdge d := by
    have hs : Nat.primesLE (upperRef d) ⊆ tails d ∪ Nat.primesLE (lowerEdge d) := by
      intro p hp
      by_cases hm : p ∈ Nat.primesLE (lowerEdge d)
      · exact mem_union.mpr (Or.inr hm)
      exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hp,hm⟩))
    have h0 := (card_le_card hs).trans (card_union_le _ _)
    exact h0.trans (Nat.add_le_add_left hl _)
  have h2 : lowerEdge d * (12*d) ≤ upperRef d := by
    rw [upperRef,show 3*d=2*d+d by omega,pow_add]
    exact Nat.mul_le_mul_left _ (exp_margin hd)
  have h3 := h.trans (Nat.mul_le_mul_right (3*d) h1)
  linarith only [h2,h3]

theorem window_size {j d n : ℕ} (hd : d=2^j) (h : 8 ≤ d) (hn : n ∈ window5 d) :
    size n = d := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_filter.mp hn).1
  have hl' : 2*d ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) hl.le
  have hu' : Nat.log 2 n < 3*d+1 := by
    apply Nat.log_lt_of_lt_pow (by omega)
    have h0 : lowerEdge d < upperRef d := Nat.pow_lt_pow_right (by decide) (by omega)
    rw [pow_succ]
    unfold upperRef at *
    omega
  unfold size
  have he : Nat.log 2 (Nat.log 2 n + 1) = j+1 := by
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · rw [pow_succ,← hd]; omega
    · rw [pow_succ,pow_succ,← hd]; omega
  rw [he,Nat.add_sub_cancel,← hd]

theorem window_card {d : ℕ} (hd : 8 ≤ d) : 2 * (window5 d).card ≤ upperRef d := by
  have h : (window5 d).card ≤ upperRef d / 2 := by
    rw [← card_range (upperRef d/2)]
    apply card_le_card_of_injOn (fun n => (n-lowerEdge d-1)/2)
    · intro n hn
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hn
      obtain ⟨h₃,h₄⟩ := mem_Ioc.mp h₁
      obtain ⟨m,hm⟩ := h₂
      apply mem_range.mpr
      change (n-lowerEdge d-1)/2 < upperRef d / 2
      obtain ⟨k,hk⟩ := (Even.pow_of_ne_zero (by decide : Even (2:ℕ))
        (by omega : 3*d ≠ 0) : Even (upperRef d))
      change upperRef d = k+k at hk
      rw [hk] at h₄ ⊢
      omega
    · intro n hn m hm hnm
      obtain ⟨h₁,k,hk⟩ := mem_filter.mp hn
      obtain ⟨h₂,l,hl⟩ := mem_filter.mp hm
      obtain ⟨_,_⟩ := mem_Ioc.mp h₁
      obtain ⟨_,_⟩ := mem_Ioc.mp h₂
      change (n-lowerEdge d-1)/2 = (m-lowerEdge d-1)/2 at hnm
      omega
  omega
end
end GN55
#print axioms GN55.head_count
#print axioms GN55.tail_count
#print axioms GN55.window_size
#print axioms GN55.window_card

namespace GN55
open Finset
noncomputable section

theorem heads_ok (d : ℕ) : smallPrimeSet (heads d) d := by
  intro p hp
  obtain ⟨hne,hp⟩ := mem_erase.mp hp
  obtain ⟨hl,hp⟩ := Nat.mem_primesLE.mp hp
  have := hp.two_le
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two hne
  exact ⟨by omega,hp,by omega⟩

theorem tails_ok {d : ℕ} (hd : 8 ≤ d) {q : ℕ} (hq : q ∈ tails d) :
    lowerEdge d < q ∧ q ≤ upperRef d ∧ 3 ≤ q ∧ q.Prime := by
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hq
  obtain ⟨ha,hb⟩ := Nat.mem_primesLE.mp h₁
  have hl : lowerEdge d < q := lt_of_not_ge fun h => h₂ (Nat.mem_primesLE.mpr ⟨h,hb⟩)
  have := edge_gap hd
  have : 0 < d*d := by positivity
  exact ⟨hl,ha,by omega,hb⟩

theorem hits_window {d : ℕ} (hd : 8 ≤ d) {p q : ℕ} (hp : p ∈ heads d)
    (hq : q ∈ tails d) : p + q ∈ window5 d := by
  obtain ⟨h₁,h₂,h₃⟩ := heads_ok d p hp
  obtain ⟨hl,hr,h₄,h₅⟩ := tails_ok hd hq
  have := edge_gap hd
  obtain ⟨a,ha⟩ := h₂.odd_of_ne_two (by omega)
  obtain ⟨b,hb⟩ := h₅.odd_of_ne_two (by omega)
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,⟨a+b+1,by omega⟩⟩

theorem spread_scalar {X d P Q S k R : ℕ}
    (hp : 0 < P) (hk : 4*d*k ≤ P) (hq : X ≤ Q*(4*d)) (hs : 2*S ≤ X)
    (he : P*Q ≤ S*k+R*(P-k)) : X ≤ 8*d*R := by
  have h0 := he.trans (Nat.add_le_add_left (Nat.mul_le_mul_left R (Nat.sub_le P k)) _)
  have h1 := Nat.mul_le_mul_left (2*P) hq
  have h2 := Nat.mul_le_mul hs hk
  have h3 := Nat.mul_le_mul_left (8*d) h0
  apply Nat.le_of_mul_le_mul_left _ hp
  linarith only [h1,h2,h3]

theorem spreading {j d : ℕ} (hd : d = 2^j) (hj : 3 ≤ j) {k : ℕ}
    (hk : 4*d*k ≤ (heads d).card) :
    upperRef d ≤ 8*d*((window5 d).filter fun n => k < (cells n).card).card := by
  have h : 8 ≤ d := by rw [hd]; exact Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hj
  have hp : 0 < (heads d).card := card_pos.mpr ⟨3,mem_erase.mpr ⟨by decide,
    Nat.mem_primesLE.mpr ⟨by nlinarith,by decide⟩⟩⟩
  apply spread_scalar hp hk (tail_count h) (window_card h)
  exact rich_interval (fun _ hn => window_size hd h hn) (heads_ok d)
    (fun _ hq => (tails_ok h hq).2.2) (fun _ hp _ hq => hits_window h hp hq) k

theorem spreading_numeric {j d : ℕ} (hd : d = 2^j) (hj : 3 ≤ j) {k : ℕ}
    (hk : (4*d*k+1)*(2*j+1) ≤ 2*(d*d)) :
    upperRef d ≤ 8*d*((window5 d).filter fun n => k < (cells n).card).card := by
  apply spreading hd hj
  have hh := Nat.le_of_mul_le_mul_right (hk.trans (head_count hd hj)) (by omega)
  omega

theorem one_head {j d p : ℕ} (hd : d = 2^j) (hj : 3 ≤ j) (hp : p ∈ heads d) :
    upperRef d ≤ ((window5 d).filter fun n => p ∈ visible n).card * (4*d) := by
  have h : 8 ≤ d := by rw [hd]; exact Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hj
  apply (tail_count h).trans
  apply Nat.mul_le_mul_right
  apply card_le_card_of_injOn (fun q => p+q)
  · intro q hq
    have hn := hits_window h hp hq
    refine mem_filter.mpr ⟨hn,?_⟩
    apply hits_good (P := heads d) (Q := tails d) (by rw [window_size hd h hn]; exact heads_ok d)
      (fun _ hu => (tails_ok h hu).2.2)
    exact mem_filter.mpr ⟨hp,by simpa using hq,Nat.le_add_right _ _⟩
  · intro q _ r _ he
    exact Nat.add_left_cancel he
end
end GN55
#print axioms GN55.spreading
#print axioms GN55.spreading_numeric
#print axioms GN55.one_head

namespace GN55
open Finset
noncomputable section

theorem grid_min {n : ℕ} (hn : 65536 ≤ n) : 8 ≤ size n := by
  have h1 : 16 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) hn
  have h2 : 4 ≤ Nat.log 2 (Nat.log 2 n + 1) := Nat.le_log_of_pow_le (by decide)
    (show 16 ≤ Nat.log 2 n+1 by omega)
  exact Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 3 ≤ Nat.log 2 (Nat.log 2 n+1)-1)

theorem mark_small {n p q : ℕ} (hn : 65536 ≤ n) (hp : 3 ≤ p)
    (hp' : p.Prime) (hs : p ≤ 7) (hq : 3 ≤ q) (hq' : q.Prime) (he : n=p+q) :
    Even n ∧ p ∈ visible n ∧ pos n p = (0,p/2) := by
  have hd := grid_min hn
  have h0 := (good_iff n p).mpr ⟨⟨hp,hp'⟩,by rw [he,Nat.add_sub_cancel_left]; exact ⟨hq,hq'⟩⟩
  have hu : p/2 < size n := by omega
  obtain ⟨a,ha⟩ := hp'.odd_of_ne_two (by omega)
  obtain ⟨b,hb⟩ := hq'.odd_of_ne_two (by omega)
  exact ⟨⟨a+b+1,by omega⟩,mem_filter.mpr ⟨h0,by simp [Nat.div_eq_of_lt hu]⟩,
    by simp [pos,Nat.div_eq_of_lt hu,Nat.mod_eq_of_lt hu]⟩

def streak (q : ℕ) :=
  ∀ p ∈ ({3,5,7} : Finset ℕ), Even (p+q) ∧ p ∈ visible (p+q) ∧ pos (p+q) p = (0,p/2)

theorem prime_streak {q : ℕ} (hq : 65533 ≤ q) (hp : q.Prime) : streak q := by
  intro p h
  simp only [mem_insert,mem_singleton] at h
  apply mark_small (q := q) (by omega) (by omega) _ (by omega) (by omega) hp rfl
  rcases h with rfl|rfl|rfl <;> decide

theorem no_blank_run {x : ℕ} (hx : 65536 ≤ x) :
    ∃ q, q.Prime ∧ x < 3+q ∧ 7+q ≤ 2*x ∧ streak q := by
  obtain ⟨q,hq,hl,hu⟩ := Nat.exists_prime_lt_and_le_two_mul (x-3) (by omega)
  obtain ⟨a,ha⟩ := hq.odd_of_ne_two (by omega)
  exact ⟨q,hq,by omega,by omega,prime_streak (by omega) hq⟩

open scoped Classical in
def streakStarts (d : ℕ) := (tails d).filter streak

theorem streak_count {d : ℕ} (hd : 8 ≤ d) :
    upperRef d ≤ (streakStarts d).card*(4*d) := by
  have ht : 65536 ≤ lowerEdge d :=
    Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 16 ≤ 2*d)
  have he : streakStarts d = tails d := by
    classical
    unfold streakStarts
    apply filter_true_of_mem
    intro q hq
    obtain ⟨h₁,_,_,h₂⟩ := tails_ok hd hq
    exact prime_streak (by omega) h₂
  rw [he]
  exact tail_count hd

theorem streak_cap {n : ℕ} {Q : Finset ℕ} (hq : ∀ q ∈ Q, 3 < q ∧ q.Prime) :
    (hits n {3,5,7} Q).card ≤ 2 := by
  have hh : ∃ p ∈ ({3,5,7} : Finset ℕ), p ∉ hits n {3,5,7} Q := by
    by_contra! h
    have hr (p : ℕ) (hp : p ∈ ({3,5,7} : Finset ℕ)) : (n-p)%3 ≠ 0 ∧ p ≤ n := by
      obtain ⟨_,h₁,h₂⟩ := mem_filter.mp (h p hp)
      obtain ⟨h₃,h₄⟩ := hq _ h₁
      exact ⟨prime3_res h₄ h₃.ne',h₂⟩
    have := hr 3 (by decide)
    have := hr 5 (by decide)
    have := hr 7 (by decide)
    omega
  obtain ⟨p,hp,hno⟩ := hh
  have hs : hits n {3,5,7} Q ⊆ ({3,5,7} : Finset ℕ).erase p := by
    intro q h
    exact mem_erase.mpr ⟨by rintro rfl; contradiction,(mem_filter.mp h).1⟩
  apply (card_le_card hs).trans
  rw [card_erase_of_mem hp]
  decide

def occupiedResidue (d r : ℕ) :=
  (window5 d).filter fun n => n%3 = r ∧ (visible n).Nonempty

theorem residue_lower {d r : ℕ} (hd : 8 ≤ d) (hr : r < 3) :
    upperRef d ≤ (occupiedResidue d r).card * (8*d) := by
  let S := (window5 d).filter fun n => n%3=r
  let A := ({3,5,7} : Finset ℕ)
  let Q := tails d
  let F := fun n => hits n A Q
  have hc : Q.card ≤ ∑ n ∈ S, (F n).card := by
    rw [← card_sigma]
    have hsel (q : ℕ) : ∃ p ∈ A, (p+q)%3=r := by
      simp only [A,mem_insert,mem_singleton]
      by_cases h : (3+q)%3=r
      · exact ⟨3,by omega,h⟩
      by_cases h' : (5+q)%3=r
      · exact ⟨5,by omega,h'⟩
      exact ⟨7,by omega,by omega⟩
    choose p hp he using hsel
    apply card_le_card_of_injOn (fun q => (⟨p q+q,p q⟩ : Σ _ : ℕ, ℕ))
    · intro q hq
      have hp' : p q ∈ heads d := by
        have ha := hp q
        simp only [A,mem_insert,mem_singleton] at ha
        have hb : 7 ≤ 2*(d*d) := by nlinarith
        exact mem_erase.mpr ⟨by omega,Nat.mem_primesLE.mpr ⟨by omega,by
          rcases ha with h|h|h <;> rw [h] <;> decide⟩⟩
      exact mem_sigma.mpr ⟨mem_filter.mpr ⟨hits_window hd hp' hq,he q⟩,
        mem_filter.mpr ⟨hp q,by simpa using hq,Nat.le_add_right _ _⟩⟩
    · intro q _ t _ h
      have h₁ : p q+q = p t+t := congrArg Sigma.fst h
      have h₂ : p q = p t := congrArg (fun a : Σ _ : ℕ, ℕ => a.2) h
      omega
  have ht : 65536 ≤ lowerEdge d :=
    Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 16 ≤ 2*d)
  have hc' : ∑ n ∈ S, (F n).card ≤ (occupiedResidue d r).card*2 := by
    have hsub : occupiedResidue d r = S.filter (fun n => (visible n).Nonempty) := by
      ext n; simp [occupiedResidue,S,and_assoc]
    rw [hsub,← Nat.cast_id ((S.filter fun n => (visible n).Nonempty).card),
      ← nsmul_eq_mul,← sum_const]
    conv_rhs => rw [sum_filter]
    apply sum_le_sum
    intro n hn
    split_ifs with hv
    · apply streak_cap
      intro q hq
      obtain ⟨hl,_,_,h₄⟩ := tails_ok hd hq
      exact ⟨by omega,h₄⟩
    · apply le_of_eq
      rw [card_eq_zero]
      apply eq_empty_of_forall_notMem
      intro p hp
      obtain ⟨ha,hb,hc₀⟩ := mem_filter.mp hp
      obtain ⟨hl,_,_,h₄⟩ := tails_ok hd hb
      apply hv
      have hst := (prime_streak (by omega : 65533 ≤ n-p) h₄ p ha).2.1
      rw [Nat.add_sub_of_le hc₀] at hst
      exact ⟨p,hst⟩
  have hh := Nat.mul_le_mul_right (4*d) (hc.trans hc')
  exact (tail_count hd).trans (by convert hh using 1; ring)
end
end GN55
#print axioms GN55.no_blank_run
#print axioms GN55.streak_count
#print axioms GN55.residue_lower

namespace GN55
open Matrix Finset
noncomputable section

def actual (d n : ℕ) := assembled d (fun i j t => weighted n (mark d i j t))

theorem actual_equal (n : ℕ) : actual (size n) n = integerBlock n := by
  ext i j
  simp only [actual,assembled,integerBlock,Matrix.of_apply,mark_sum]

theorem actual_low {d n : ℕ} (hd : size n = d) (hw : ¬ witness n) :
    (realM (actual d n)).rank + 2 ≤ Fintype.card (Ix d) := by
  subst d
  rw [actual_equal]
  simpa [realM,Ix] using noWitness hw ℝ

def jumpCells (d n m : ℕ) : ℤ :=
  ∑ i : Fin d, ∑ j : Fin d, ∑ t : Fin 3,
    (weighted n (mark d i j t)-weighted m (mark d i j t))^2

theorem jumpCells_eq (d n m : ℕ) :
    squares (actual d n - actual d m) = 2 * jumpCells d n m := by
  have he : actual d n - actual d m = assembled d (fun i j t =>
      weighted n (mark d i j t)-weighted m (mark d i j t)) := by
    ext ⟨a,i⟩ ⟨b,j⟩
    fin_cases a <;> fin_cases b <;> simp [actual,assembled] <;> ring
  rw [he,squares_assembled]
  rfl

def refOK (d m : ℕ) (H L : ℤ) :=
  ∃ U a, fits (actual d m) U a ∧ H * squares U ≤ L * a^2

theorem spend {d n m : ℕ} {H L : ℤ} (hp : 0 ≤ H) (hd : size n = d)
    (hw : ¬ witness n) (hm : refOK d m H L) : H ≤ L * (2 * jumpCells d n m) := by
  obtain ⟨U,a,hf,hc⟩ := hm
  let J := actual d n - actual d m
  have hu : a^2 ≤ squares U * squares J := by
    apply le_trans _ (squares_mul _ _)
    apply transfer _ _ _ _ hf
    rw [show actual d m + J = actual d n by unfold J; abel]
    exact actual_low hd hw
  rw [← jumpCells_eq]
  apply (mul_le_mul_iff_right₀ (sq_pos_of_ne_zero hf.1)).mp
  have hm := mul_le_mul_of_nonneg_left hu hp
  have hm' := mul_le_mul_of_nonneg_right hc (squares_nn J)
  change a^2 * H ≤ a^2 * (L * squares J)
  linear_combination hm + hm'

theorem ref_bound {d : ℕ} {R E : Finset ℕ} {H L : ℤ} (hp : 0 ≤ H)
    (hd : ∀ n ∈ E, size n = d) (hw : ∀ n ∈ E, ¬ witness n)
    (hr : ∀ m ∈ R, refOK d m H L) :
    (R.card:ℤ) * E.card * H ≤ 2*L*∑ m ∈ R, ∑ n ∈ E, jumpCells d n m := by
  have ht (m : ℕ) (hm : m ∈ R) (n : ℕ) (hn : n ∈ E) :
      H ≤ 2 * L * jumpCells d n m := by
    convert spend hp (hd n hn) (hw n hn) (hr m hm) using 1
    ring
  have hh := sum_le_sum (s := R) fun m hm => sum_le_sum (s := E) (ht m hm)
  simpa only [sum_const,nsmul_eq_mul,← mul_sum,mul_assoc] using hh

theorem bad_run {d b l : ℕ} {R : Finset ℕ} {H L : ℤ} (hp : 0 ≤ H)
    (hd : ∀ i < l, size (b+2*i) = d) (hw : ∀ i < l, ¬ witness (b+2*i))
    (hr : ∀ m ∈ R, refOK d m H L) :
    (R.card:ℤ) * l * H ≤ 2*L*∑ m ∈ R, ∑ i ∈ range l, jumpCells d (b+2*i) m := by
  have ht (m : ℕ) (hm : m ∈ R) (i : ℕ) (hi : i ∈ range l) :
      H ≤ 2 * L * jumpCells d (b+2*i) m := by
    have hi' := mem_range.mp hi
    convert spend hp (hd i hi') (hw i hi') (hr m hm) using 1
    ring
  have hh := sum_le_sum (s := R) fun m hm => sum_le_sum (s := range l) (ht m hm)
  simpa only [sum_const,card_range,nsmul_eq_mul,← mul_sum,mul_assoc] using hh

end
end GN55
#print axioms GN55.jumpCells_eq
#print axioms GN55.ref_bound
#print axioms GN55.bad_run

namespace GN55
open Matrix Finset
noncomputable section
variable {d : ℕ}

def firstMoment (S : Finset ℕ) (U : Matrix (Ix d) (Ix d) ℤ) :=
  ∑ n ∈ S, (U*actual d n).trace
def secondMoment (S : Finset ℕ) (U : Matrix (Ix d) (Ix d) ℤ) :=
  ∑ n ∈ S, squares (U*actual d n)

theorem batch_cost {S E : Finset ℕ} (hs : E ⊆ S) (hd : ∀ n ∈ E, size n = d)
    (hw : ∀ n ∈ E, ¬ witness n) (U : Matrix (Ix d) (Ix d) ℤ) (a b : ℤ) :
    (E.card:ℤ) * (2*a^2) ≤ (S.card:ℤ) * ((3*(d:ℤ))*a^2) -
      2*a*b*firstMoment S U + b^2*secondMoment S U := by
  let g := fun n => squares (a • (1 : Matrix (Ix d) (Ix d) ℤ) - (b • U)*actual d n)
  have h1 : (E.card:ℤ)*(2*a^2) ≤ ∑ n ∈ S, g n := by
    rw [← nsmul_eq_mul,← sum_const]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (f := g) (fun _ _ _ => squares_nn _))
    exact sum_le_sum fun n hn => integer_cost _ _ _ (actual_low (hd n hn) (hw n hn))
  simp only [g,Matrix.smul_mul,squares_expand,sum_add_distrib,sum_sub_distrib,← mul_sum,
    sum_const,nsmul_eq_mul,Ix,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,
    Nat.cast_ofNat] at h1
  rw [mul_left_comm (3*(d:ℤ)) (S.card:ℤ)] at h1
  exact h1

theorem batch_bound {S E : Finset ℕ} (hp : 0 < d) (hs : E ⊆ S) (hd : ∀ n ∈ E, size n = d)
    (hw : ∀ n ∈ E, ¬ witness n) (hS : S.Nonempty) (U : Matrix (Ix d) (Ix d) ℤ) :
    (firstMoment S U)^2 ≤ ((S.card:ℤ) * (3*(d:ℤ)) - 2*E.card)*secondMoment S U := by
  have hh : 0 < (S.card:ℤ) * (3*(d:ℤ)) - 2*E.card := by
    have h1 : 0 < (S.card:ℤ) := by exact_mod_cast card_pos.mpr hS
    have h2 : (E.card:ℤ) ≤ S.card := by exact_mod_cast card_le_card hs
    have h3 : 1 ≤ (d:ℤ) := by omega
    nlinarith
  have h := batch_cost hs hd hw U (firstMoment S U) ((S.card:ℤ) * (3*(d:ℤ)) - 2*E.card)
  apply (mul_le_mul_iff_right₀ hh).mp
  linear_combination h

theorem batch_some {S : Finset ℕ} (hd : ∀ n ∈ S, size n = d)
    (hn : ∀ n ∈ S, 65536 ≤ n) (hS : S.Nonempty) (U : Matrix (Ix d) (Ix d) ℤ)
    (ht : (S.card:ℤ) * (3*(d:ℤ)-2)*secondMoment S U < (firstMoment S U)^2) :
    ∃ n ∈ S, witness n ∧ Large (size n) (freq n) := by
  by_contra! hx
  have hw (n : ℕ) (h : n ∈ S) : ¬ witness n := fun hw =>
    hx n h hw (fun _ _ _ _ hr => enough hr (size_even (hn n h)) ((witness_iff n).mp hw))
  obtain ⟨m,hm⟩ := hS
  have hp : 0 < d := by rw [← hd m hm]; unfold size; positivity
  have hh := batch_bound hp (Subset.refl S) hd hw ⟨m,hm⟩ U
  linarith only [hh,ht]
end
end GN55
#print axioms GN55.batch_bound
#print axioms GN55.batch_some

namespace GN55
open Matrix Finset
noncomputable section
variable {d : ℕ}

def atom5 (d : ℕ) (i j : Ix d) (p : ℕ) :=
  assembled d (fun x y t => mark d x y t p) i j

def projected (U : Matrix (Ix d) (Ix d) ℤ) (i j : Ix d) (p : ℕ) :=
  ∑ a : Ix d, U i a * atom5 d a j p

theorem entry_sum (d n : ℕ) (i j : Ix d) :
    actual d n i j = weighted n (atom5 d i j) := by
  obtain ⟨a,i⟩ := i
  obtain ⟨b,j⟩ := j
  fin_cases a <;> fin_cases b <;> simp [actual,atom5,assembled,weighted]

theorem projected_prime_sum (U : Matrix (Ix d) (Ix d) ℤ) (i j : Ix d) (n : ℕ) :
    (U * actual d n) i j = weighted n (projected U i j) := by
  simp only [Matrix.mul_apply,entry_sum,weighted,projected,mul_sum]
  rw [sum_comm]

def partners (S : Finset ℕ) (p : ℕ) := ∑ n ∈ S, prime3 (n-p)

theorem first_count {S : Finset ℕ} {N : ℕ} (hs : ∀ n ∈ S, n ≤ N) (f : ℕ → ℤ) :
    ∑ n ∈ S, weighted n f = ∑ p ∈ range N, force f p * partners S p := by
  rw [sum_congr rfl (fun n hn => weighted_range n N f (by have := hs n hn; omega)),sum_comm]
  simp only [force,partners,mul_sum]

theorem second_count {S : Finset ℕ} {N : ℕ} (hs : ∀ n ∈ S, n ≤ N) (f : ℕ → ℤ) :
    ∑ n ∈ S, (weighted n f)^2 =
      ∑ p ∈ range N, ∑ q ∈ range N, force f p * force f q * pairDiff S p q 0 0 := by
  have step (n : ℕ) (hn : n ∈ S) :
      (weighted n f)^2 =
      ∑ p ∈ range N, ∑ q ∈ range N, force f p * force f q *
        (prime3 (n-p) * prime3 (n-q)) := by
    rw [weighted_range n N f (by have := hs n hn; omega),sq,sum_mul]
    apply sum_congr rfl
    intro p _
    rw [mul_sum]
    apply sum_congr rfl
    intro q _
    unfold force
    ring
  rw [sum_congr rfl step,sum_comm]
  apply sum_congr rfl
  intro p _
  rw [sum_comm]
  simp only [pairDiff,mul_sum,Nat.add_zero]

theorem moment_one {S : Finset ℕ} {N : ℕ} (hs : ∀ n ∈ S, n ≤ N)
    (U : Matrix (Ix d) (Ix d) ℤ) :
    firstMoment S U =
      ∑ i : Ix d, ∑ p ∈ range N, force (projected U i i) p * partners S p := by
  simp only [firstMoment,Matrix.trace,Matrix.diag,projected_prime_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => first_count hs _

theorem moment_two {S : Finset ℕ} {N : ℕ} (hs : ∀ n ∈ S, n ≤ N)
    (U : Matrix (Ix d) (Ix d) ℤ) :
    secondMoment S U =
      ∑ i : Ix d, ∑ j : Ix d, ∑ p ∈ range N, ∑ q ∈ range N,
        force (projected U i j) p * force (projected U i j) q * pairDiff S p q 0 0 := by
  simp only [secondMoment,squares,projected_prime_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => second_count hs _

theorem pair_cross {S : Finset ℕ} (hs : ∀ n ∈ S, n%3 ≠ 0)
    {p q : ℕ} (hp : 3 < p) (hp' : p.Prime) (hq : 3 < q) (hq' : q.Prime)
    (hr : p%3 ≠ q%3) :
    pairDiff S p q 0 0 ≤ 1 := by
  let A := ({max p q+3} : Finset ℕ)
  have hh (n : ℕ) (hn : n ∈ S) :
      prime3 (n-p+0) * prime3 (n-q+0) ≤ if n ∈ A then (1:ℤ) else 0 := by
    simp only [Nat.add_zero,prime3]
    split_ifs with h₁ h₂ h₃ <;> norm_num
    have h4 : n-p ≠ 3 ∧ n-q ≠ 3 := by
      simp only [A,mem_singleton] at h₃
      omega
    have ha : p ∈ core n :=
      mem_filter.mpr ⟨(good_iff n p).mpr ⟨⟨hp.le,hp'⟩,h₁⟩,hp.ne',h4.1⟩
    have hb : q ∈ core n :=
      mem_filter.mpr ⟨(good_iff n q).mpr ⟨⟨hq.le,hq'⟩,h₂⟩,hq.ne',h4.2⟩
    have := core_res ha
    have := core_res hb
    have := hs n hn
    omega
  have h := sum_le_sum hh
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one] at h
  apply le_trans h
  have hc : (S.filter fun n => n ∈ A).card ≤ A.card :=
    card_le_card fun _ hn => (mem_filter.mp hn).2
  rw [show A.card=1 by simp [A]] at hc
  exact_mod_cast hc

end
end GN55
#print axioms GN55.moment_one
#print axioms GN55.moment_two
#print axioms GN55.pair_cross
