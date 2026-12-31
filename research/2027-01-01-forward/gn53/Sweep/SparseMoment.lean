import AffineHits
/- Finite second moment for the number of hits. The sum expansion reuses
   the centered kernel and diagonal/cross lemmas from AffineHits. -/
namespace GN53.General.Sparse
open Finset
noncomputable section
set_option maxHeartbeats 1200000
variable {P : ℕ} [Fact (Nat.Prime P)]

def hits (U : Finset ℕ) (T : Finset (ZMod P)) (s : ZMod P × ZMod P) :=
  U.filter fun x => ev s x ∈ T
def wt (U : Finset ℕ) (T : Finset (ZMod P)) : ℝ := U.card * (T.card:ℝ)
def loss (U : Finset ℕ) (T : Finset (ZMod P)) (s : ZMod P × ZMod P) :=
  4 * ((P:ℝ) * (hits U T s).card - wt U T)^2 / (wt U T)^2

lemma raw {U : Finset ℕ} (T : Finset (ZMod P)) (ha : ∀ x ∈ U, x < P) :
    ∑ s, ((P:ℝ) * (hits U T s).card - wt U T)^2 ≤ (P:ℝ)^3 * wt U T := by
  let f := fun s x => score T (ev s x)
  have he (s) : (P:ℝ) * (hits U T s).card - wt U T = ∑ x ∈ U, f s x := by
    have he' (x : ℕ) : f s x = (if ev s x ∈ T then (P:ℝ) else 0) - T.card := by
      unfold f score
      split <;> simp
    simp only [he',sum_sub_distrib,← sum_filter,sum_const,nsmul_eq_mul,hits,wt]
    ring
  simp_rw [he,sq,sum_mul,mul_sum]
  rw [sum_comm,show (P:ℝ)^3 * wt U T = U.card * ((P:ℝ)^3*T.card) by unfold wt; ring,
    ← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun x hx => ?_
  rw [sum_comm,sum_eq_single_of_mem x hx]
  · exact diagonal T x
  · intro y hy hne
    apply cross
    intro he'
    apply hne.symm
    simpa [ZMod.val_natCast_of_lt (ha x hx),ZMod.val_natCast_of_lt (ha y hy)] using
      congrArg ZMod.val he'

lemma loss_sum {U : Finset ℕ} {T : Finset (ZMod P)} (ha : ∀ x ∈ U, x < P)
    (hw : 0 < wt U T) :
    ∑ s, loss U T s ≤ (P:ℝ)^2 * (4 * (P / wt U T)) := by
  unfold loss
  rw [← sum_div,← mul_sum]
  apply (div_le_iff₀ (by positivity)).mpr
  refine (mul_le_mul_of_nonneg_left (raw T ha) (show (0:ℝ) ≤ 4 by norm_num)).trans_eq ?_
  field_simp

lemma loss_nonneg (U : Finset ℕ) (T : Finset (ZMod P)) (s : ZMod P × ZMod P) :
    0 ≤ loss U T s := by unfold loss; positivity

lemma many {U : Finset ℕ} {T : Finset (ZMod P)} {s : ZMod P × ZMod P}
    (hw : 0 < wt U T) (hs : loss U T s < 1) :
    wt U T < 2 * (P:ℝ) * (hits U T s).card := by
  have ht := (div_lt_iff₀ (show 0 < (wt U T)^2 by positivity)).mp hs
  by_contra! hn
  nlinarith [mul_nonneg (show 0 ≤ wt U T - 2*(P:ℝ)*(hits U T s).card by linarith)
    (show 0 ≤ wt U T - P*(hits U T s).card by linarith)]

#print axioms loss_sum
#print axioms many
end
end GN53.General.Sparse
