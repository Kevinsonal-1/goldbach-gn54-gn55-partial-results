import Mass
import GridSum
import Density
open Finset Real Filter GN53.Packets GN53.Packets.Slice GN53.ChenMean
open scoped Classical
noncomputable section
namespace GN53.ChenGrid
set_option maxHeartbeats 2400000

variable {k n p b x : ℕ}

lemma coords (hn : 0 < n) (hl : 0 < log n) (hm : Mid n p b) :
    levelBin n p ∈ Ico 3072 8192 ∧
    levelBin n b ∈ Ico (a (levelBin n p)) (r (levelBin n p)+1) ∧
    (light n p ↔ levelBin n p < 7168) ∧
    p ∈ primes n (levelBin n p) ∧ b ∈ primes n (levelBin n b) := by
  obtain ⟨hp,hb,h₁,h₂,h₃,h₄⟩ := hm
  have hip : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hib : (0:ℝ) < b := by exact_mod_cast hb.pos
  have hin : (0:ℝ) < n := by exact_mod_cast hn
  have hx := log_le_log hin (by exact_mod_cast h₁ : (n:ℝ) ≤ p^8)
  have hy := log_le_log (pow_pos hin 7) (by exact_mod_cast h₃ : (n:ℝ)^7 ≤ b^24)
  have hz := log_lt_log (by positivity : 0 < (p:ℝ)*b*b) (by exact_mod_cast h₄ : (p:ℝ)*b*b < n)
  rw [log_pow,Nat.cast_ofNat] at hx
  rw [log_pow,log_pow,Nat.cast_ofNat,Nat.cast_ofNat] at hy
  rw [log_mul (by positivity) hib.ne',log_mul hip.ne' hib.ne'] at hz
  have ht : 0 < stepLog n := by unfold stepLog; positivity
  have he : 24576*stepLog n = log n := by unfold stepLog; ring
  obtain ⟨u,v⟩ := bands hl hp.pos
  obtain ⟨y,z⟩ := bands hl hb.pos
  have h₅ : levelBin n p ≤ levelBin n b := Nat.floor_mono
    (div_le_div_of_nonneg_right (log_le_log hip (by exact_mod_cast h₂)) ht.le)
  have h₆ : 3072 ≤ levelBin n p := by
    by_contra! h
    have he' : (levelBin n p:ℝ)+1 ≤ 3072 := by exact_mod_cast h
    linarith only [he,v,hx,mul_le_mul_of_nonneg_right he' ht.le]
  have h₇ : 7168 ≤ levelBin n b := by
    by_contra! h
    have he' : (levelBin n b:ℝ)+1 ≤ 7168 := by exact_mod_cast h
    linarith only [he,z,hy,mul_le_mul_of_nonneg_right he' ht.le]
  have h₈ : levelBin n p + 2*levelBin n b < 24576 := by
    have he' : (levelBin n p:ℝ) + 2*levelBin n b < 24576 :=
      lt_of_mul_lt_mul_right (by linarith only [he,hz,u,y] :
        ((levelBin n p:ℝ)+2*levelBin n b)*stepLog n < 24576*stepLog n) ht.le
    exact_mod_cast he'
  have he' : light n p ↔ levelBin n p < 7168 := by
    have hv : light n p ↔ 24*log p < 7*log n := by
      unfold light
      rw [← Nat.cast_lt (α:=ℝ),Nat.cast_pow,Nat.cast_pow,
        ← Real.log_lt_log_iff (by positivity) (by positivity),log_pow,log_pow]
      norm_num
    rw [hv]
    constructor
    · intro h
      by_contra! hh
      have hh' : (7168:ℝ) ≤ levelBin n p := by exact_mod_cast hh
      linarith only [h,he,u,mul_le_mul_of_nonneg_right hh' ht.le]
    intro h
    have hh' : (levelBin n p:ℝ)+1 ≤ 7168 := by exact_mod_cast h
    linarith only [he,v,mul_le_mul_of_nonneg_right hh' ht.le]
  have h₉ : b ≤ n := (Nat.le_mul_of_pos_left _ (Nat.mul_pos hp.pos hb.pos)).trans h₄.le
  exact ⟨mem_Ico.mpr (by omega), mem_Ico.mpr (by unfold a r; omega), he',
    mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨h₂.trans h₉,hp⟩,rfl⟩,
    mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨h₉,hb⟩,rfl⟩⟩

lemma separate (h₁ : Mark n x True) (h₂ : Mark n x False) : False := by
  obtain ⟨p,b,⟨hp,_,_,_,_,_⟩,hx,he⟩ := h₁
  obtain ⟨q,c,⟨hq,hc,_,_,hc',_⟩,hy,he'⟩ := h₂
  have h : p ∣ q*c := hy ▸ (hx.symm ▸ dvd_mul_right p b : p ∣ x)
  rcases hp.dvd_mul.mp h with hd|hd
  · exact he'.mpr ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd ▸ he.mp trivial)
  have h' := he.mp trivial
  rw [(Nat.prime_dvd_prime_iff_eq hp hc).mp hd] at h'
  exact h'.not_ge hc'

lemma floor_lower (hk : 2200 ≤ k) (hn : 2^k ≤ n) (hu : n < 2*2^k)
    (hl : 2 ≤ stepLog n) (hp : p.Prime) (hb : b.Prime) :
    ((s (levelBin n p)-levelBin n b:ℕ):ℝ) * stepLog n ≤ log (floorJ k n (p*b)) := by
  obtain ⟨h₀,hy,_,_,_,_,_,hlow⟩ := scale hk hn hu
  have hq := log_floorJ hk hn hu (p*b)
  by_cases hm : s (levelBin n p) < levelBin n b
  · rw [Nat.sub_eq_zero_of_le hm.le,Nat.cast_zero,zero_mul]
    exact hq.1.le
  have ht := Nat.lt_mul_div_succ (n-5*len k) (Nat.mul_pos hp.pos hb.pos)
  have hj : cut k ≤ floorJ k n (p*b) := le_max_left _ _
  have hf : (n-5*len k)/(p*b) ≤ floorJ k n (p*b) := le_max_right _ _
  have he : n ≤ 4*(p*b)*floorJ k n (p*b) := by
    have h := Nat.mul_le_mul_left (p*b) (by omega :
      (n-5*len k)/(p*b)+1 ≤ 2*floorJ k n (p*b))
    unfold low at hlow
    linarith only [h,ht,show n ≤ 2*(n-5*len k) by omega]
  have hi : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb.pos
  have hj' : 0 < (floorJ k n (p*b):ℝ) := by exact_mod_cast (by omega : 0 < floorJ k n (p*b))
  have hlog := log_le_log hi (by exact_mod_cast he :
    (n:ℝ) ≤ 4*((p:ℝ)*b)*floorJ k n (p*b))
  rw [log_mul (by positivity) hj'.ne',log_mul (by norm_num) (by positivity),log_mul hp'.ne' hb'.ne'] at hlog
  have h₄ : log 4 ≤ 2 := by
    rw [show (4:ℝ)=2^2 by norm_num,log_pow,Nat.cast_ofNat]
    linarith [Real.log_two_lt_d9]
  have hs : 24576*stepLog n = log n := by unfold stepLog; ring
  have ht' : 0 < log n := by linarith
  have hu' : log p < ((levelBin n p:ℝ)+1)*stepLog n := (bands ht' hp.pos).2
  have hv' := (bands ht' hb.pos).2
  rw [Nat.cast_sub (le_of_not_gt hm)]
  by_cases hh : levelBin n p+3 ≤ 24576
  · unfold s
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_ofNat,Nat.cast_ofNat]
    linarith only [hlog,h₄,hs,hu',hv',hl]
  have h₁ : s (levelBin n p) = 0 := by unfold s; omega
  rw [h₁,Nat.cast_zero]
  exact (mul_nonpos_of_nonpos_of_nonneg (by simp) (by linarith)).trans hq.1.le

lemma inside {i j : ℕ} (hi : i ∈ Ico 3072 8192) (hj : j ∈ Ico (a i) (r i+1)) :
    0 < i ∧ 0 < j ∧ 0 < s i-j := by
  have := mem_Ico.mp hi
  have := mem_Ico.mp hj
  unfold a r at *
  unfold s
  omega

lemma point (hk : 2200 ≤ k) (hn : 2^k ≤ n) (hu : n < 2*2^k)
    (hl : 2 ≤ stepLog n) (hx : coeff k n (log n) x ≠ 0) :
    ∃ i ∈ Ico 3072 8192, ∃ j ∈ Ico (a i) (r i+1),
      ∃ p ∈ primes n i, ∃ b ∈ primes n j, x = p*b ∧
      16*coeff k n (log n) x/x ≤ 24576*w i / ((s i-j:ℕ):ℝ)*(1/p)*(1/(b:ℝ)) := by
  have hh : 0 < log n := by unfold stepLog at hl; linarith
  have hd : Mark n x True ∨ Mark n x False := by
    by_contra! he
    simp [coeff,side,he.1,he.2] at hx
  have hs : ∃ p b, Mid n p b ∧ x=p*b ∧ (Mark n x True ↔ light n p) := by
    rcases hd with h|h
    · obtain ⟨p,b,hm,he,h₁⟩ := h
      exact ⟨p,b,hm,he,iff_of_true (show Mark n x True from ⟨p,b,hm,he,h₁⟩) (h₁.mp trivial)⟩
    obtain ⟨p,b,hm,he,h₁⟩ := h
    exact ⟨p,b,hm,he,iff_of_false (fun h => separate h ⟨p,b,hm,he,h₁⟩) h₁.mpr⟩
  obtain ⟨p,b,hm,rfl,hiff⟩ := hs
  obtain ⟨hi,hj,he,hp,hb⟩ := coords (by omega) hh hm
  have eq : 16*coeff k n (log n) (p*b) =
      (w (levelBin n p):ℝ)*log n/log (floorJ k n (p*b)) := by
    have hiff' := hiff.trans he
    by_cases h : Mark n (p*b) True
    · simp only [coeff,side,w,ite_eq_left h,ite_eq_right (separate h),ite_eq_left (hiff'.mp h),
        Nat.cast_one]
      ring
    simp only [coeff,side,w,ite_eq_right h,ite_eq_left (hd.resolve_left h),
      ite_eq_right (mt hiff'.mpr h),Nat.cast_ofNat]
    ring
  refine ⟨_,hi,_,hj,p,hp,b,hb,rfl,?_⟩
  have hz : 0 < ((s (levelBin n p)-levelBin n b:ℕ):ℝ) := by exact_mod_cast (inside hi hj).2.2
  have hr := floor_lower hk hn hu hl hm.1 hm.2.1
  have ht : 0 < stepLog n := by linarith
  rw [eq,Nat.cast_mul]
  refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_left
    (by positivity) (mul_pos hz ht) hr) (by positivity : 0 ≤ (p:ℝ)*b)).trans_eq ?_
  rw [show log n = 24576*stepLog n by unfold stepLog;ring]
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hm.1.pos
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hm.2.1.pos
  field_simp


#print axioms coords
#print axioms floor_lower
#print axioms point
end GN53.ChenGrid


