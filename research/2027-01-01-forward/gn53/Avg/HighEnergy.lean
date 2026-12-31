import Strong
namespace GN53.Slots.High
open Finset Radial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

def total (w : Finset ℕ) := ∑ i ∈ w, i
def sums (Q : Finset ℕ) (h : ℕ) := (Q.powersetCard h).image total
def reps (Q : Finset ℕ) (h t : ℕ) := ((Q.powersetCard h).filter fun w => total w = t).card
def energy (Q : Finset ℕ) (h : ℕ) := ∑ t ∈ sums Q h, (reps Q h t)^2
def Rich (Q : Finset ℕ) (h r : ℕ) : Prop :=
  ∀ T ⊆ Q, Q.card ≤ 5*T.card → (4*h+1)^r < (sums T h).card

theorem collision_bound (Q : Finset ℕ) (h : ℕ) :
    (Q.card.choose h)^2 ≤ (sums Q h).card * energy Q h := by
  have hh : (Q.powersetCard h).card = ∑ t ∈ sums Q h, reps Q h t :=
    card_eq_sum_card_fiberwise (f:=total) (fun _ hx => mem_image_of_mem _ hx)
  have hc := sum_mul_sq_le_sq_mul_sq (sums Q h) (fun _ => 1) (reps Q h)
  simp only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one,← hh,card_powersetCard] at hc
  exact hc

lemma energy_mono {A B : Finset ℕ} (hs : A ⊆ B) (h : ℕ) : energy A h ≤ energy B h := by
  have ht : A.powersetCard h ⊆ B.powersetCard h := by
    intro w hw
    exact mem_powersetCard.mpr ⟨(mem_powersetCard.mp hw).1.trans hs,(mem_powersetCard.mp hw).2⟩
  have hh : sums A h ⊆ sums B h := image_mono total ht
  apply le_trans _ (sum_le_sum_of_subset hh (f:=fun t => (reps B h t)^2))
  exact sum_le_sum fun t _ => Nat.pow_le_pow_left (card_le_card (filter_subset_filter _ ht)) _

theorem rich_of_energy {Q : Finset ℕ} {h r : ℕ}
    (he : (4*h+1)^r * energy Q h < ((Q.card/5).choose h)^2) : Rich Q h r := by
  intro T ht hs
  by_contra! hx
  have h0 : Q.card/5 ≤ T.card := by omega
  exact he.not_ge ((Nat.pow_le_pow_left (Nat.choose_le_choose h h0) 2).trans
    ((collision_bound T h).trans (Nat.mul_le_mul hx (energy_mono ht h))))

#print axioms collision_bound
#print axioms rich_of_energy
end
end GN53.Slots.High
