import Cover11
namespace GN53.Packets.Slice.Front
open Real Finset
noncomputable section
set_option maxHeartbeats 2000000

def ix (k : ℕ) := k/1000000
def level (k : ℕ) := 2^(49994*k/100000)

lemma low_window {k : ℕ} (hk : 10000000000 ≤ k) :
    2^(k-ix k) ≤ len k := by
  let a := ix k/2
  have ha : 5000 ≤ a := by unfold a ix;omega
  have hg := growth (a:=a) (by omega)
  have hh : 32*step k ≤ 2^(ix k) := by
    have h := (step_bounds k).2
    have hr := Nat.pow_le_pow_left hg 2
    rw [←pow_mul] at hr
    refine le_trans ?_ (hr.trans (Nat.pow_le_pow_right (by decide) (by unfold a;omega : a*2 ≤ ix k)))
    have he : k ≤ 2000000*(a+1) := by unfold a ix;omega
    nlinarith
  have hs : 0 < step k := by have := (step_bounds k).1;omega
  apply (Nat.le_div_iff_mul_le (by positivity : 0<32*step k)).mpr
  refine le_trans (Nat.mul_le_mul_left _ hh) ?_
  rw [←pow_add,Nat.sub_add_cancel (by unfold ix;omega : ix k ≤ k)]
  unfold XL
  omega

lemma size_nat {k n : ℕ} (hk : 10000000000 ≤ k) (hn : 2^k≤n) (hu : n<2*2^k) :
    1 ≤ len k ∧ 5*len k+1 < n ∧ n ≤ 128*(k+1)*len k := by
  have hl : 1≤len k := le_trans (Nat.one_le_pow _ _ (by decide)) (low_window hk)
  have h₁ := (arithmetic (show 2200 ≤ k by omega)).2.2
  have h₂ := (step_bounds k).2
  have h₃ : XL k < (32*step k)*(len k+1) :=
    Nat.lt_mul_div_succ _ (by have := (step_bounds k).1;omega)
  unfold XL at h₃
  have hx := Nat.mul_le_mul (show 32*step k ≤ 64*(k+1) by omega)
    (show len k+1 ≤ 2*len k by omega)
  refine ⟨hl,?_,by linarith only [hx,h₃,hu]⟩
  nlinarith

lemma cutoff {n : ℕ} (hn : 1 ≤ n) : ∃ z : ℕ, ∀ l : ℕ, l ≤ z ↔ l^8<n := by
  let S := (range n).filter fun l => l^8<n
  have hs : S.Nonempty := ⟨0,by simp [S,show 0<n by omega]⟩
  refine ⟨S.max' hs,fun l => ⟨fun h =>
    lt_of_le_of_lt (Nat.pow_le_pow_left h 8) (mem_filter.mp (max'_mem S hs)).2,fun h =>
      le_max' S l (mem_filter.mpr ⟨mem_range.mpr
        ((Nat.le_self_pow (by decide : (8:ℕ)≠0) l).trans_lt h),h⟩)⟩⟩

lemma z_bounds {k n z : ℕ} (hk : 10000000000 ≤ k) (hn : 2^k≤n) (hu : n<2*2^k)
    (cut : ∀ l : ℕ, l ≤ z ↔ l^8<n) :
    10^8*(k+1)^3 ≤ z ∧ z ≤ 4*len k := by
  have hz : 2^(k/9) ≤ z := (cut _).mpr (by
    rw [←pow_mul]
    exact lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide : 1<2) (by omega)) hn)
  have hl : k+1 ≤ 2^(k/100) := by have := growth (a:=k/100) (by omega);omega
  constructor
  · refine le_trans (Nat.mul_le_mul (by decide : 10^8 ≤ 2^27) (Nat.pow_le_pow_left hl 3)) ?_
    rw [←pow_mul,←pow_add]
    exact (Nat.pow_le_pow_right (by decide) (by omega : 27+k/100*3 ≤ k/9)).trans hz
  by_contra! h
  have he := (cut z).mp le_rfl
  have h₁ := Nat.pow_le_pow_left ((low_window hk).trans (show len k ≤ z by omega)) 8
  rw [←pow_mul] at h₁
  rw [←pow_succ'] at hu
  have h₂ := Nat.pow_le_pow_right (by decide : 0<2)
    (by unfold ix; omega : k+1 ≤ (k-ix k)*8)
  omega

lemma logs {k n : ℕ} (hk : 10000000000 ≤ k) (hn : 2^k≤n) (hu : n<2*2^k) :
    0 < log n ∧ log n ≤ (k:ℝ)+1 ∧
    log n ≤ (100001/100000)*log (4*len k:ℕ) ∧
    3999/8000*log n ≤ log (level k) ∧
    log (level k) ≤ 49999/100000*log (4*len k:ℕ) := by
  have hl := low_window hk
  have he : 2^(k-ix k) ≤ 4*len k := by omega
  have h₀ := log_le_log (by positivity : 0 < (2:ℝ)^k) (by exact_mod_cast hn : (2:ℝ)^k ≤ n)
  have h₁ := log_le_log (by positivity : 0 < (2:ℝ)^(k-ix k))
    (by exact_mod_cast he : (2:ℝ)^(k-ix k) ≤ (4*len k:ℕ))
  rw [←pow_succ'] at hu
  have h₂ := log_le_log (by exact_mod_cast (show 0<n by have : 0<2^k := (by positivity);omega))
    (by exact_mod_cast hu.le : (n:ℝ) ≤ 2^(k+1))
  rw [log_pow] at h₀ h₁ h₂
  rw [level,Nat.cast_pow,Nat.cast_ofNat,log_pow]
  have ht : 0 < log 2 := log_pos (by norm_num)
  have h₃ : (100000:ℝ)*(↑(k+1:ℕ):ℝ) ≤ 100001*(↑(k-ix k:ℕ):ℝ) := by
    exact_mod_cast (show 100000*(k+1) ≤ 100001*(k-ix k) by unfold ix;omega)
  have h₄ : (3999:ℝ)*(↑(k+1:ℕ):ℝ) ≤ 8000*(↑(49994*k/100000:ℕ):ℝ) := by
    exact_mod_cast (show 3999*(k+1) ≤ 8000*(49994*k/100000) by omega)
  have h₅ : (100000:ℝ)*(↑(49994*k/100000:ℕ):ℝ) ≤ 49999*(↑(k-ix k:ℕ):ℝ) := by
    exact_mod_cast (show 100000*(49994*k/100000) ≤ 49999*(k-ix k) by unfold ix;omega)
  have hp : 0 < (k:ℝ) := by exact_mod_cast (show 0<k by omega)
  refine ⟨(mul_pos hp ht).trans_le h₀,?_,?_,?_,?_⟩
  · rw [Nat.cast_add,Nat.cast_one] at h₂
    nlinarith [log_two_lt_d9]
  · linarith only [h₁,h₂,mul_le_mul_of_nonneg_right h₃ ht.le]
  · linarith only [h₂,mul_le_mul_of_nonneg_right h₄ ht.le]
  linarith only [h₁,mul_le_mul_of_nonneg_right h₅ ht.le]

#print axioms low_window
#print axioms z_bounds
#print axioms logs
end
end GN53.Packets.Slice.Front
