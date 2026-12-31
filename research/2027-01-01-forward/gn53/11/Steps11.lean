import Line11
namespace GN53.Net
noncomputable section
set_option maxHeartbeats 1500000

lemma next_cell {x : ℝ} (hx : 1 ≤ x) (hu : x < 15) :
    U (cell x+1) ≤ U (cell x) ∧ V (cell x+1) ≤ V (cell x) := by
  obtain ⟨h₁,h₂⟩ := middle hx hu
  have h := of_decide_eq_true (slopes h₁ h₂)
  exact ⟨h.1,h.2.2.1⟩

lemma lower_easy {x : ℝ} (hx : 1 ≤ x) (hu : x < 2) : 1 ≤ fee V x := by
  obtain ⟨h₁,h₂⟩ := middle hx (by linarith)
  obtain ⟨_,_,hv,hw,_,h⟩ := of_decide_eq_true (slopes h₁ h₂)
  have hi : cell x < 200 := by
    have : (cell x:ℝ) < 200 := by linarith [(idx (by linarith : 0≤x)).1]
    exact_mod_cast this
  rw [ite_eq_left hi] at h
  have hh : (200000000:ℝ) ≤ V (cell x+1) := by exact_mod_cast h.trans hw
  rw [fee,le_div_iff₀ (by unfold M;linarith)]
  exact le_trans (by unfold M;linarith) (hh.trans (sides V (by linarith : 0≤x) hv).1)

lemma through {x y c g : ℝ} {A : ℕ → ℕ} (hy : 0 < y) (hx : 0 < x)
    (he : x = (1-g)*y)
    (hd : val A y+(y-x)*(M*c) ≤ val A x) :
    fee A y + g*c ≤ (1-g)*fee A x := by
  have hm : (1-g)*(M*y) = M*x := by rw [he];ring
  have ht : (1-g)*(val A x/(M*x))*(M*y)=val A x := by
    rw [mul_right_comm,hm]
    exact mul_div_cancel₀ _ (by unfold M; positivity)
  unfold fee
  apply le_of_mul_le_mul_right _ (show 0<M*y by unfold M;positivity)
  rw [add_mul,div_mul_cancel₀ _ (by unfold M;positivity),ht]
  linarith only [hd,congrArg (fun t => t*(M*c)) he]

lemma upper_step {x y g : ℝ} (hx : 1≤x) (hu : x<15)
    (hxy : x≤y) (hy : y≤x+1/100) (he : x=(1-g)*y) :
    fee U y+g*(if x<3 then 1 else fee V (x-1)) ≤ (1-g)*fee U x := by
  obtain ⟨h₁,h₂⟩ := middle hx hu
  obtain ⟨hm,hn,_,_,h,_⟩ := of_decide_eq_true (slopes h₁ h₂)
  apply through (by linarith) (by linarith) he
  have hi := idx (by linarith : 0≤x)
  split
  · rename_i h₀
    have hc : cell x < 300 := by exact_mod_cast (show (cell x:ℝ) < 300 by linarith)
    rw [ite_eq_left hc] at h
    refine drop U (by linarith) hxy hy ?_ ?_
    · rw [←Nat.cast_sub hm,mul_one]
      unfold M
      exact_mod_cast h.1
    rw [←Nat.cast_sub hn,mul_one]
    unfold M
    exact_mod_cast h.2
  rename_i h₀
  have hc : ¬ cell x < 300 := by
    have : 299 < cell x := by exact_mod_cast (show (299:ℝ) < cell x by linarith)
    omega
  rw [ite_eq_right hc] at h
  have ht := (next_cell (by linarith : 1≤x-1) (by linarith)).2
  exact drop U (by linarith) hxy hy (slope U V (by linarith) ht h.1 hm)
    (slope U V (by linarith) ht h.2 hn)

lemma lower_step {x y g : ℝ} (hx : 2≤x) (hu : x<15)
    (hxy : x≤y) (hy : y≤x+1/100) (he : x=(1-g)*y) :
    fee V y+g*fee U (x-1) ≤ (1-g)*fee V x := by
  obtain ⟨h₁,h₂⟩ := middle (by linarith : 1≤x) hu
  obtain ⟨_,_,hm,hn,_,h⟩ := of_decide_eq_true (slopes h₁ h₂)
  apply through (by linarith) (by linarith) he
  have hi := idx (by linarith : 0≤x)
  have hc : ¬ cell x < 200 := by
    have : 199 < cell x := by exact_mod_cast (show (199:ℝ) < cell x by linarith)
    omega
  rw [ite_eq_right hc] at h
  have ht := (next_cell (by linarith : 1≤x-1) (by linarith)).1
  exact drop V (by linarith) hxy hy (slope V U hx ht h.1 hm) (slope V U hx ht h.2 hn)

#print axioms upper_step
#print axioms lower_step
end
end GN53.Net
