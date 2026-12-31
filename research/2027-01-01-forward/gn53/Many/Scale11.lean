import Tree11
namespace GN53.Packets.Fresh
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

lemma shift_limit {k n : ℕ} (hk : 30000 ≤ k) (hu : n<2*2^k) :
    n ≤ 128*(k+1)*len k := by
  obtain ⟨h₁,h₂⟩ := step_bounds k
  have hp : 0<len k := by
    have := (width_info (show 2200 ≤ k by omega)).1
    have := (arithmetic (show 2200 ≤ k by omega)).2.1
    have : width k ≤ lower k := Nat.div_le_self _ _
    omega
  have h₀ : XL k < 32*step k*(len k+1) := Nat.lt_mul_div_succ _ (by omega)
  have hh := Nat.mul_le_mul (show 32*step k ≤ 64*(k+1) by omega)
    (show len k+1 ≤ 2*len k by omega)
  change n<XL k at hu
  linarith only [hh,h₀,hu]

lemma density {k n H a : ℕ} (hk : 30000 ≤ k) (hu : n<2*2^k)
    (hs : len k ≤ 128000*(k+1)^2*H) (hh : H ≤ 6*((k+1)*k)*a) :
    n ≤ (k+1)^7*a := by
  refine (shift_limit hk hu).trans ((Nat.mul_le_mul_left _ (hs.trans
    (Nat.mul_le_mul_left _ hh))).trans ?_)
  have h₁ := Nat.mul_le_mul_right a (Nat.mul_le_mul_left (6*(k+1)) (Nat.le_succ k))
  have h₂ : 128*128000*6 ≤ (k+1)^2 :=
    (by decide : 128*128000*6 ≤ 30000^2).trans (Nat.pow_le_pow_left (by omega) _)
  linarith only [Nat.mul_le_mul_left (128*(k+1)*(128000*(k+1)^2)) h₁,
    Nat.mul_le_mul_right ((k+1)^5*a) h₂]

lemma root_pick {k n : ℕ} {A : Finset ℕ} (hk : 30000 ≤ k) (hn : 2^k ≤ n)
    (hc : n ≤ (k+1)^7*A.card) (ha : ∀ v∈A, clean n (2^(k/9)) v) :
    Pick n (k/3) A := by
  have hp : 0<n := (by positivity : 0<2^k).trans_le hn
  have ha' : 0<A.card := Nat.pos_of_mul_pos_left (hp.trans_le hc)
  have h₁ : k+1 ≤ 2^(k/100) := by
    have := growth (a:=k/100) (by omega)
    omega
  have hz : 3≤(2:ℕ)^(k/9) := (by decide : 3≤2^2).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have h₂ : 8*(k/3)*(k+1)^7 < 2^(k/9) := by
    refine lt_of_le_of_lt (Nat.mul_le_mul
      (Nat.mul_le_mul (le_refl 8) (show k/3 ≤ 2^(k/100) by omega))
      (Nat.pow_le_pow_left h₁ 7)) ?_
    rw [show (8:ℕ)=2^3 by decide,←pow_mul,←pow_add,←pow_add]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have h₃ : 3^(k/3) ≤ 2^(8*(k/15+1)) := by
    rw [pow_mul]
    refine le_trans ?_ (Nat.pow_le_pow_left (by decide : 3^5 ≤ 2^8) (k/15+1))
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h₄ : 3^(k/3)*((k+1)^7)^2 < n := by
    refine lt_of_lt_of_le (lt_of_le_of_lt
      (Nat.mul_le_mul h₃ (Nat.pow_le_pow_left (Nat.pow_le_pow_left h₁ 7) 2)) ?_) hn
    simp only [←pow_mul,←pow_add]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  apply choose_tree hz n (q:=1) ⟨0,rfl⟩ (by omega)
    (by rw [one_mul]; exact (Nat.lt_pow_self (by decide : 1<3)).le) (by omega) ha
    (by unfold Same;intro u _ v _;omega)
  · linarith only [Nat.mul_le_mul_left (8*(k/3)) hc,Nat.mul_lt_mul_of_pos_right h₂ ha']
  rw [one_mul]
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (((k+1)^7)^2))
  linarith only [Nat.mul_lt_mul_of_pos_left h₄ hp,Nat.pow_le_pow_left hc 2]

#print axioms shift_limit
#print axioms density
#print axioms root_pick
end
end GN53.Packets.Fresh
