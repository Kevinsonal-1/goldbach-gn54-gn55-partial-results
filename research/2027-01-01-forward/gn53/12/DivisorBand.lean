import DivisorMajor
/- Adapted from BulkCircle.low_full, low_mask, low_geometry,
   low_fixed, divisor_band in ../knapsack/eighth/Narrow8.lean.
   We retain the factor u/φ(u), simultaneously for every small divisor.
   Upstream credits as in Narrow8 and Base8 (Apache-2.0), including
   Clrs17 PR #138 via the WindowBessel helpers. -/
namespace GN53.Slots
open Finset Filter MeasureTheory
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open GoldbachMajorArc BulkCircle
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

def lowBand (x : ℕ) := (BulkCircle.target x).filter fun n =>
  ∃ u : ℕ, 0<u ∧ u ∣ n ∧ u ≤ (F x)^2 ∧
    ((good x n).card:ℝ) * (Real.log x)^2 ≤ density u * ((length x:ℝ)/100)

theorem low_full {x L R D n : ℕ} (hux : L+D+1≤x) (hur : R+D+1≤x)
    (hL : L = left x) (hD : D = length x) {u : ℕ}
    (hn : ((good x n).card:ℝ) * (Real.log x)^2 ≤ density u * ((length x:ℝ)/100)) :
    (∫ t in (0:ℝ)..1, cross L R D n t).re ≤ density u * ((D:ℝ)/100) := by
  let f := fun k : ℕ => if k ≤ n ∧ n-k ≤ x then
    ((ww L D k:ℂ)*(ww R D (n-k):ℂ)) else 0
  have hf : (∫ t in (0:ℝ)..1, cross L R D n t) = ∑ k ∈ range (x+1), f k := by
    unfold cross
    simp_rw [as_mask _ _ _ hux,as_mask _ _ _ hur]
    exact WindowBessel.ExceptionalCoefficients.product_coefficient (ww L D) (ww R D) n x
  rw [hf,Complex.re_sum]
  have bound (A k : ℕ) (hx : k ≤ x) : 0 ≤ ww A D k ∧ ww A D k ≤ Real.log x := by
    have h0 : 1 ≤ x := by omega
    have hl := Real.log_nonneg (by exact_mod_cast h0 : (1:ℝ) ≤ x)
    unfold ww
    split
    · refine ⟨pw_nonneg _,?_⟩
      unfold primeWeight
      split
      · rename_i hp
        exact Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hx)
      · exact hl
    · exact ⟨le_rfl,hl⟩
  calc
    _ ≤ ∑ k ∈ range (x+1), if k ∈ good x n then (Real.log x)^2 else 0 := by
      apply sum_le_sum
      intro k hk
      unfold f
      split
      · rename_i hi
        rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_re,
          Complex.ofReal_im,Complex.ofReal_im,zero_mul,sub_zero]
        split
        · rw [sq]
          obtain ⟨hl,hu⟩ := bound L k (Nat.le_of_lt_succ (mem_range.mp hk))
          obtain ⟨hv,hw⟩ := bound R (n-k) hi.2
          exact mul_le_mul hu hw hv (hl.trans hu)
        · rename_i hg
          unfold ww primeWeight
          split_ifs <;> try simp
          exfalso
          apply hg
          apply mem_filter.mpr
          subst L D
          exact ⟨hk,by tauto⟩
      · rw [Complex.zero_re]
        split <;> positivity
    _ = ((good x n).card:ℝ) * (Real.log x)^2 := by
      rw [← sum_filter,show (range (x+1)).filter (fun k => k ∈ good x n) = good x n by
        ext k
        exact mem_filter.trans (and_iff_right_of_imp fun h => (mem_filter.mp h).1)]
      simp
    _ ≤ _ := by rw [hD]; exact hn

theorem low_mask {x L R D M H : ℕ} {T : ℝ} {A : Set ℝ}
    (hux : L+D+1≤x) (hur : R+D+1≤x) (hL : L = left x) (hD : D = length x)
    (hA : MeasurableSet A) (hT : 0≤T)
    (hmajor : ∀ n∈(Ico (M-H) M) ∩ lowBand x, ∀ u : ℕ, 0<u → u ∣ n → u ≤ (F x)^2 →
      density u * ((D:ℝ)/90) ≤ (∫ t in (0:ℝ)..1, A.indicator (cross L R D n) t).re)
    (hminor : ∀ t∈Set.Icc (0:ℝ) 1, t∉A → ‖S R D t‖ ≤ T) :
    (((Ico (M-H) M) ∩ lowBand x).card:ℝ)*((D:ℝ)/1000)^2 ≤ T^2 * (((x:ℝ)+1)*(Real.log x)^2) := by
  let Tset := (Ico (M-H) M) ∩ lowBand x
  let minor (n : ℕ) := ∫ t in (0:ℝ)..1, Aᶜ.indicator (cross L R D n) t
  have hsub : Tset ⊆ range M := fun n hn => mem_range.mpr (mem_Ico.mp (mem_inter.mp hn).1).2
  have hf (n : ℕ) (hn : n∈Tset) : ((D:ℝ)/1000)^2 ≤ ‖minor n‖^2 := by
    obtain ⟨u,hu,hd,hq,hs⟩ := (mem_filter.mp (mem_inter.mp hn).2).2
    have hfull := low_full hux hur hL hD hs
    have hcont : Continuous (cross L R D n) := by unfold cross S primeSum phase; fun_prop
    have hsplit := (WindowBessel.ExceptionalCoefficients.indicator_integral_split hA (hcont.intervalIntegrable 0 1))
    have hRe := congrArg Complex.re hsplit
    rw [Complex.add_re] at hRe
    rw [← hRe] at hfull
    apply pow_le_pow_left₀ (by positivity)
    linarith only [hmajor n hn u hu hd hq,hfull,mul_le_mul_of_nonneg_right (one_le_density hu) (Nat.cast_nonneg (α:=ℝ) D), (abs_le.mp (Complex.abs_re_le_norm (minor n))).1]
  have hmoment : (∑ n ∈ range M, ‖minor n‖^2) ≤ T^2 * ∑ k ∈ range (x+1), (ww L D k)^2 := by
    unfold minor cross
    simp_rw [as_mask _ _ _ hur] at hminor
    simp_rw [as_mask _ _ _ hux,as_mask _ _ _ hur]
    exact WindowBessel.minorFourthMoment x M (ww L D) (ww R D) A T hA hT hminor
  calc
    _ = ∑ _n ∈ Tset, ((D:ℝ)/1000)^2 := by simp [Tset]
    _ ≤ ∑ n ∈ Tset, ‖minor n‖^2 := sum_le_sum hf
    _ ≤ _ := (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)).trans
      (hmoment.trans (mul_le_mul_of_nonneg_left (mask_energy x L D) (sq_nonneg _)))
theorem low_geometry {e x M : ℕ} (hx : 100≤x) (hD : 0 < length x) (hsmall : 100*block e x≤x)
    (hJ : ((Ico (M-block e x) M) ∩ lowBand x).Nonempty) :
    0 < left x ∧ left x + length x + 1 ≤ x ∧
    0<start x M ∧ start x M+length x+1≤x ∧ x≤4*start x M ∧
    ∀ n∈(Ico (M-block e x) M) ∩ lowBand x, ∃ m : ℕ,
      n=m+(left x+1)+(start x M+1) ∧ m≤length x ∧ length x-m≤block e x+1 := by
  obtain ⟨v,hv⟩ := hJ
  obtain ⟨hi,hh⟩ := mem_inter.mp hv
  have hvI := mem_Ico.mp hi
  have hvT := mem_Ico.mp (mem_filter.mp (mem_filter.mp hh).1).1
  have hblk : block e x ≤ length x := by
    unfold block length
    rw [root_succ,←mul_assoc]
    exact Nat.div_le_div_left (Nat.mul_le_mul_right _ (by have := rpos e x; omega)) (by have := Fpos x; positivity)
  have := len_le x
  dsimp [start,left]
  refine ⟨by omega,by omega,by omega,by omega,by omega,?_⟩
  intro n hn
  have hIn := mem_Ico.mp (mem_inter.mp hn).1
  refine ⟨n+length x-M,?_⟩
  omega
-- Private count_algebra from Narrow8.lean, lines 931–952.
private theorem count_algebra (e : ℕ) (x d l c y : ℝ) (hx : 1≤x) (hl : 0<l)
    (hy : 0≤y) (hd : x≤64*d)
    (h : y*(d/1000)^2 ≤ (c*x/l^(e+10))^2*((x+1)*l^2)) :
    y ≤ (2*64000^2*c^2)*x/l^(2*e+18) := by
  have hx0 : 0<x := by linarith
  have hd' : 0≤d := by linarith
  have hp : y*(x/64000)^2 ≤ (c*x/l^(e+10))^2*((x+1)*l^2) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith : x/64000 ≤ d/1000) 2) hy).trans h
  rw [le_div_iff₀ (by positivity)]
  have hmax := mul_le_mul_of_nonneg_right (by linarith : x+1≤2*x) (by positivity : 0 ≤ (64000:ℝ)^2*c^2)
  have hL : (l^(e+10))^2 = l^(2*e+18)*l^2 := by
    rw [← pow_mul, ← pow_add]; congr 1; ring
  field_simp at hp
  rw [hL] at hp
  have hpos : (0:ℝ) < l^2 := by positivity
  have h6 : y*l^(2*e+18) ≤ 64000^2*c^2*(x+1) := by
    have h5 : y*l^(2*e+18)*l^2 ≤ 64000^2*c^2*(x+1)*l^2 := by
      calc y*l^(2*e+18)*l^2 = y*(l^(2*e+18)*l^2) := by ring
        _ ≤ 64000^2*c^2*(x+1)*l^2 := hp
    exact le_of_mul_le_mul_right h5 hpos
  linarith only [h6, hmax]

theorem low_fixed (e : ℕ) :
    ∀ᶠ x : ℕ in atTop, ∀ M : ℕ,
      ((((Ico (M-block (e+3) x) M) ∩ lowBand x).card:ℝ)) ≤ boundC e*x/(Real.log x)^(2*(e+2)+18) := by
  filter_upwards [eventually_grid (e+4), divisor_major (2*(e+3)+36) (by omega), minor_window (e+3),
    eventually_ge_atTop (100:ℕ)] with x hgrid hmaj hmin hx100
  intro M
  let T := (Ico (M-block (e+3) x) M) ∩ lowBand x
  by_cases hT : T.Nonempty
  · obtain ⟨hH,hHx,hsmall,hnum,hxD,hsep,hshort⟩ := grid_bounds (e+3) x hgrid
    let L := left x
    let R := start x M
    let D := length x
    let Q := cut (e+3) x
    have hD : 0<D := by omega
    obtain ⟨hl,hux,hr,hur,hxRg,freq⟩ := low_geometry hx100 hD hsmall hT
    have hxQ : x ≤ 64*D*Q := by
      refine hxD.trans (Nat.mul_le_mul_left _ ?_)
      exact Nat.le_self_pow (by omega : 2*(e+3)+36 ≠ 0) (F x)
    have hDR : D≤R := by have h := len_le x; unfold D; omega
    have hxR : (1:ℝ)≤x := by exact_mod_cast (show 1≤x by omega)
    have hlog : 0<Real.log x := Real.log_pos (by exact_mod_cast (show 1<x by omega))
    let A := GoldbachBlockGeometry.arcs Q D
    have hmajor (n : ℕ) (hn : n∈T) (u : ℕ) (hu : 0<u) (hd : u ∣ n) (hq : u ≤ (F x)^2) :
        density u * ((D:ℝ)/90) ≤ (∫ t in (0:ℝ)..1, A.indicator (cross L R D n) t).re := by
      obtain ⟨m,heq,hmd,hdm⟩ := freq n hn
      have he := (mem_filter.mp (mem_filter.mp (mem_inter.mp hn).2).1).2
      have hmd' : (D:ℝ) ≤ (block (e+3) x:ℝ)+1+m := by
        exact_mod_cast (show D ≤ block (e+3) x+1+m by omega)
      have huQ : u ≤ Q := hq.trans (Nat.pow_le_pow_right (Fpos x) (by omega : 2 ≤ 2*(e+3)+36))
      refine hmaj L R D n m hxQ hl hux hr hur heq he hmd hsep ?_ u hu hd huQ
      exact (mul_le_mul_of_nonneg_left (by linarith only [hmd'] : (D:ℝ)-m≤block (e+3) x+1) (by positivity)).trans hshort
    have hm := low_mask (A:=A) hux hur rfl rfl (GoldbachEstermann.measurable_block_arcs _ _)
      (by positivity : 0≤(2:ℝ)^((e+3)+11)*x/(Real.log x)^((e+3)+10)) hmajor (hmin R D hxRg hD hDR hur)
    have hf := Fcap (show 2 ≤ x by omega)
    apply count_algebra (e+2) x ((D:ℝ)*(F x:ℝ)) _ (4*(2:ℝ)^((e+3)+11)) _ hxR hlog
      (Nat.cast_nonneg _) (by rw [← mul_assoc]; exact_mod_cast hxD)
    calc
      _ = (((T.card:ℝ)*((D:ℝ)/1000)^2)*(F x:ℝ)^2) := by ring
      _ ≤ _ := (mul_le_mul hm (pow_le_pow_left₀ (Nat.cast_nonneg _) hf 2)
        (sq_nonneg _) (by positivity)).trans_eq (by
          rw [show (e+3)+10=(e+2)+10+1 by omega,pow_succ]
          field_simp
          ring)
  · have he := Finset.not_nonempty_iff_eq_empty.mp hT
    change (T.card:ℝ) ≤ _
    rw [he]; simp only [card_empty,Nat.cast_zero]
    have hlog : 0<Real.log x := Real.log_pos (by exact_mod_cast (show 1<x by omega))
    refine div_nonneg (mul_nonneg (by unfold boundC; positivity) (Nat.cast_nonneg _)) ?_
    exact pow_nonneg hlog.le _

theorem divisor_band (e : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop,
    ((lowBand x).card : ℝ) * (Real.log x)^e ≤ C * x := by
  refine ⟨3000000*4^(e+4+18)*boundC e, by unfold boundC; positivity, ?_⟩
  filter_upwards [low_fixed e, eventually_grid (e+4), eventually_ge_atTop (100:ℕ)] with x hm hg hx100
  obtain ⟨hH,_,hsmall,hnum,_,_,_⟩ := grid_bounds (e+3) x hg
  have hI : (Ico (x/2) (2*(x/2))).filter (fun n => n∈lowBand x) = lowBand x := by
    ext n
    constructor
    · intro hn; exact (mem_filter.mp hn).2
    · intro hn; exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hn).1).1,hn⟩
  have short (M : ℕ) : (Ico (M-block (e+3) x) M).filter (fun n => n∈lowBand x) = (Ico (M-block (e+3) x) M) ∩ lowBand x := by
    ext n; simp
  have bound := GoldbachEstermann.dyadic_short_block_count (fun n => n∈lowBand x) hH (by omega : block (e+3) x ≤ x/2)
    (boundC e*x/(Real.log x)^(2*(e+2)+18)) (fun M _ _ => by rw [short]; exact hm M)
  rw [hI] at bound
  have hrat : (((x/2)/block (e+3) x+1:ℕ):ℝ) ≤ ((x/block (e+3) x+1:ℕ):ℝ) := by
    exact_mod_cast Nat.add_le_add_right (Nat.div_le_div_right (Nat.div_le_self x 2)) 1
  have hposB : 0 ≤ boundC e*x/(Real.log x)^(2*(e+2)+18) := by
    have hlog := Real.log_pos (by exact_mod_cast (show 1<x by omega) : (1:ℝ)<x)
    unfold boundC
    positivity
  replace bound := bound.trans (mul_le_mul_of_nonneg_right hrat hposB)
  have hlog : 0 < Real.log x := Real.log_pos (by exact_mod_cast (show 1<x by omega))
  have hfactor : ((x/block (e+3) x+1:ℕ):ℝ) ≤ (3000000*4^(e+4+18))*(Real.log x)^(e+4+18) := by
    have hnum' : ((x/block (e+3) x+1:ℕ):ℝ) ≤ 3000000*(root (e+4) x:ℝ) := by exact_mod_cast hnum
    have hc := Polylog.cutoff_le_log (e+4+18) (by omega : 2≤x)
    rw [mul_pow] at hc
    dsimp [root] at hnum'
    linarith only [hc, hnum']
  have hsplit : (Real.log x)^(2*(e+2)+18) = (Real.log x)^e * (Real.log x)^(e+4+18) := by
    rw [← pow_add]; congr 1; ring
  have key : ((lowBand x).card:ℝ) * (Real.log x)^e * (Real.log x)^(e+4+18) ≤
      (3000000*4^(e+4+18)*boundC e) * x * (Real.log x)^(e+4+18) := by
    calc ((lowBand x).card:ℝ) * (Real.log x)^e * (Real.log x)^(e+4+18)
        = ((lowBand x).card:ℝ) * (Real.log x)^(2*(e+2)+18) := by rw [hsplit]; ring
      _ ≤ (((x/block (e+3) x+1:ℕ):ℝ) * (boundC e*x/(Real.log x)^(2*(e+2)+18))) * (Real.log x)^(2*(e+2)+18) :=
          mul_le_mul_of_nonneg_right bound (pow_nonneg hlog.le _)
      _ = ((x/block (e+3) x+1:ℕ):ℝ) * (boundC e*x) := by
          have hne : (Real.log x)^(2*(e+2)+18) ≠ 0 := pow_ne_zero _ (ne_of_gt hlog)
          field_simp
      _ ≤ ((3000000*4^(e+4+18))*(Real.log x)^(e+4+18)) * (boundC e * x) := by
          exact mul_le_mul_of_nonneg_right hfactor (by unfold boundC; positivity)
      _ = (3000000*4^(e+4+18)*boundC e) * x * (Real.log x)^(e+4+18) := by ring
  have hpos : (0:ℝ) < (Real.log x)^(e+4+18) := pow_pos hlog _
  exact le_of_mul_le_mul_right key hpos

#print axioms divisor_band
end
end GN53.Slots

