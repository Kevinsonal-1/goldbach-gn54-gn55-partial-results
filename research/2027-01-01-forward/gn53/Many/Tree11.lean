import Outside11
namespace GN53.Packets.Fresh
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000

def Mutual (p : ℕ → ℕ) (t n : ℕ) := ∀ i<t,∀ j<t,i<j → Nat.Coprime (n-p i) (n-p j)
def Pick (n t : ℕ) (A : Finset ℕ) :=
  ∃ p : ℕ → ℕ, (∀ i<t,p i∈A) ∧ Mutual p t n ∧ Affine p t

theorem choose_tree {n z : ℕ} (hz : 3≤z) (m : ℕ) {q : ℕ} {A : Finset ℕ} {t : ℕ}
    (hj : ∃ j:ℕ,q=3^j) (hu : q≤3*n) (hm : n≤q*3^m) (ht : 0<t)
    (ha : ∀ v∈A, clean n z v) (hs : Same A q)
    (hd : 8*t*n < A.card*(q*z)) (hw : n*3^t < q*A.card^2) : Pick n t A := by
  induction m generalizing t q A
  all_goals
    have hq : 0<q := by obtain ⟨j,rfl⟩ := hj; positivity
    have h₁ : 1<A.card := by
      by_contra! h
      have h₂ := Nat.mul_le_mul_left q (Nat.pow_le_pow_left h 2)
      have h₃ := Nat.mul_le_mul_left n (Nat.pow_le_pow_right (by decide : 0<3) ht)
      simp only [one_pow,mul_one,pow_one] at h₂ h₃
      omega
    obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp h₁
    have hqn : q<n := by
      by_contra! hh
      have he := hs x hx y hy
      rw [Nat.mod_eq_of_lt ((ha x hx).1.trans_le hh),
        Nat.mod_eq_of_lt ((ha y hy).1.trans_le hh)] at he
      exact hne he
    try rw [pow_zero,mul_one] at hm; omega
  case succ m ih =>
    by_cases ht' : t=1
    · subst t
      refine ⟨fun _ => x,fun _ _ => hx,fun i hi j hj h => by omega,?_⟩
      intro c _ hh _ i hi
      simpa [show i=0 by omega] using hh
    obtain ⟨B,hb,hc,hB,he⟩ := third hq hs h₁
    have hj' : ∃ j:ℕ,q*3=3^j := by
      obtain ⟨j,rfl⟩ := hj
      exact ⟨j+1,(pow_succ _ _).symm⟩
    have hm' : n≤q*3*3^m := by rwa [pow_succ',←mul_assoc] at hm
    have hB' : ∀ v∈B,clean n z v := fun _ h => ha _ (hb h)
    have hd' : 8*t*n < B.card*(q*3*z) := hd.trans_le
      ((Nat.mul_le_mul_right _ hc).trans_eq (by ring))
    by_cases hg : 4*B.card ≤ 3*A.card
    · have hw' : n*3^(t-1) < q*3*B.card^2 := by
        have hh := Nat.mul_le_mul_left q (Nat.pow_le_pow_left hc 2)
        rw [show t=t-1+1 by omega,pow_succ] at hw
        linarith only [hh,hw]
      obtain ⟨p,hp,hmut,hi⟩ := ih hj' (by omega) hm' (by omega : 0<t-1)
        hB' hB (lt_of_le_of_lt (Nat.mul_le_mul_right n
          (Nat.mul_le_mul_left 8 (Nat.sub_le t 1))) hd') hw'
      obtain ⟨v,hv,hout,hcop⟩ := outside hz ha hs hj hb hp hg
        (lt_of_le_of_lt (Nat.mul_le_mul_right n (Nat.mul_le_mul_left 8 (Nat.sub_le t 1))) hd)
      have h₀ := hp 0 (by omega)
      have h₄ := GN53.extend hq (hs v hv _ (hb h₀)) (he v hv hout _ h₀)
        (fun i hi => hB _ (hp i hi) _ h₀) hi
      rw [Nat.sub_add_cancel ht] at h₄
      refine ⟨_,?_,?_,h₄⟩
      · intro i hi
        by_cases e : i=t-1
        · simpa [e] using hv
        rw [Function.update_of_ne e]
        exact hb (hp _ (by omega))
      intro i hi j hj hlt
      rw [Function.update_of_ne (show i≠t-1 by omega)]
      by_cases e : j=t-1
      · rw [e,Function.update_self]
        exact hcop _ (by omega)
      rw [Function.update_of_ne e]
      exact hmut _ (by omega) _ (by omega) hlt
    have hw' : n*3^t < q*3*B.card^2 := by
      have hh := Nat.mul_le_mul_left q (Nat.pow_le_pow_left (le_of_not_ge hg) 2)
      linarith only [hh,hw,Nat.zero_le (q*B.card^2)]
    obtain ⟨p,hp,hmut,hi⟩ := ih hj' (by omega) hm' ht hB' hB hd' hw'
    exact ⟨p,fun _ h => hb (hp _ h),hmut,hi⟩

#print axioms choose_tree
end
end GN53.Packets.Fresh
