import Arc12
namespace GN53.Arc
open Finset
open scoped Classical
set_option maxHeartbeats 1600000

lemma safe {k n H h b : ℕ} {p : ℕ → ℕ} (hk : 20≤k) (hH : 0<H)
    (hn : 16*k^2*H≤n) (hh : H≤h ∧ h≤3*H)
    (hg : ∀ i<k/3,Good k n H h (p i))
    (hb : ∀ i<k/3,part k h (h*p i/n)=b)
    (hf : Affine (fun i => h*p i/n) (k/3)) : Safe n k (k/3) p := by
  intro c hc he z
  by_contra! hbad
  let S := range (k/3)
  let q := fun i => h*p i/n
  let r := fun i => h*p i%n
  let C := ∑ i∈S,c i
  let Q := ∑ i∈S,c i*q i
  let R := ∑ i∈S,c i*r i
  let E := (∑ i∈S,c i*p i)+n*z
  have h₁ : 2*((k/3:ℕ):ℤ)<k := by omega
  have h₂ : |C|≤k := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g:=fun _ => (2:ℤ))
      (fun i hi => hc _ (mem_range.mp hi))).trans ?_)
    simp;omega
  have h₃ : |R-8*(k:ℤ)*H*C|≤(k:ℤ)*H := by
    have hh' := small (u:=1) (a:=r) (L:=8*k*H) (W:=H) hc
      (fun i hi => by simpa [Good,r] using hg i hi)
    rw [Nat.cast_one,one_mul] at hh'
    push_cast at hh'
    exact hh'.trans (mul_le_mul_of_nonneg_right h₁.le (by positivity))
  have heq : (h:ℤ)*E=n*(Q+h*z)+R := by
    have hm : (h:ℤ)*(∑ i∈S,c i*p i)=(n:ℤ)*Q+R := by
      unfold Q R
      rw [mul_sum,mul_sum,←sum_add_distrib]
      apply sum_congr rfl
      intro i _
      have h₄ : (r i:ℤ)+n*q i=(h:ℤ)*p i := by exact_mod_cast Nat.mod_add_div (h*p i) n
      linarith only [congrArg (fun x:ℤ => c i*x) h₄]
    unfold E
    linarith only [hm]
  obtain ⟨hv,hz⟩ := isolate (by exact_mod_cast hk) (by exact_mod_cast hH)
    (by exact_mod_cast hn) (by exact_mod_cast hh) h₂ h₃ hbad heq
  have hu : 0<h := by omega
  have hq (i : ℕ) (hi : i<k/3) : b*h ≤ k*q i ∧ k*q i < b*h+h := by
    have hi' := hb i hi
    change k*q i/h=b at hi'
    rw [←hi']
    refine ⟨Nat.div_mul_le_self _ _,?_⟩
    have h₄ := Nat.lt_mul_div_succ (k*q i) hu
    rw [mul_add,mul_one,mul_comm h] at h₄
    exact h₄
  have ht : |(k:ℤ)*Q|<(k:ℤ)*h := by
    have h₄ := small hc hq
    change |(k:ℤ)*Q-((b*h:ℕ):ℤ)*C|≤_ at h₄
    rw [hz,mul_zero,sub_zero] at h₄
    exact h₄.trans_lt (mul_lt_mul_of_pos_right h₁ (by positivity))
  have hz' := vanish (v:=z) (D:=(k:ℤ)*h) (E:=-(k:ℤ)*Q) (by positivity)
    (by rw [neg_mul,abs_neg];exact ht) (by linarith only [congrArg (fun a:ℤ => (k:ℤ)*a) hv])
  rw [hz',mul_zero,add_zero] at hv
  obtain ⟨i,hi,hne⟩ := he
  exact hne (hf c hc hz hv _ hi)

#print axioms safe
end GN53.Arc
