import RootSum
/- Integer shifts in a common interval. Q may be any subset of the
   prime / rough-complement candidates, with arbitrary extra conditions. -/
namespace GN53.Slots.Energy
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
variable {B : Roots} {P A Q U : Finset ℕ} {n R D b : ℕ}

lemma G_one (hb : ∀ p∈P, valid B p) (hr : 1≤R) : 1 ≤ G B P R := by
  have hm : ∅ ∈ cuts P R := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simpa [period] using hr⟩
  have hh := single_le_sum (f:=weight B)
    (fun s hs => prod_nonneg (fun p i => (wt_bounds (hb p (cut_sub hs i))).1)) hm
  simpa [weight,G] using hh

theorem root_sieve (hb : ∀ p∈P, valid B p) (hr : 1≤R) (ha : A ⊆ range D)
    (hf : ∀ x∈A, ∀ p∈P, x%p ∉ B p) :
    (A.card:ℝ) ≤ D / G B P R + (R:ℝ)^4 / (G B P R)^2 := by
  have he (x : ℕ) (hx : x∈A) : F B P R x = G B P R := by
    refine sum_congr rfl fun S hs => prod_congr rfl fun p i => ?_
    simp [localF,hf x hx p (cut_sub hs i)]
  have h1 : (A.card:ℝ)*(G B P R)^2 = ∑ x∈A, F B P R x ^ 2 := by
    rw [←nsmul_eq_mul,←sum_const]
    exact sum_congr rfl fun i hi => by rw [he i hi]
  have hh := (h1.le.trans (sum_le_sum_of_subset_of_nonneg ha
    (fun _ _ _ => sq_nonneg _))).trans (square_sum hb R D)
  have hg : 0 < G B P R := lt_of_lt_of_le zero_lt_one (G_one hb hr)
  calc
    _ ≤ (D * G B P R + (R:ℝ)^4)/(G B P R)^2 := (le_div_iff₀ (by positivity)).mpr hh
    _ = _ := by field_simp

def roots (n b : ℕ) (U : Finset ℕ) (p : ℕ) : Finset ℕ :=
  (range p).filter fun r => ∃ u∈U, (b+r+u)%p = 0 ∨ (b+r+u)%p = n%p

def starts (Q U : Finset ℕ) (b D : ℕ) : Finset ℕ :=
  (range D).filter fun x => ∀ u∈U, b+x+u ∈ Q

def eligible (n x : ℕ) :=
  x.Prime ∧ x < n ∧ ∀ p : ℕ, Nat.Prime p → p ∣ (n-x) → n ≤ p^8

theorem fixed_shifts (hr : 1≤R) (hq : ∀ y∈Q, eligible n y)
    (hp : ∀ p∈P, Nat.Prime p ∧ p<b ∧ p^8<n ∧ 2*(roots n b U p).card ≤ p) :
    ((starts Q U b D).card:ℝ) ≤
      D / G (roots n b U) P R + (R:ℝ)^4 / (G (roots n b U) P R)^2 := by
  refine root_sieve (fun p i => ⟨(hp p i).1,filter_subset _ _,(hp p i).2.2.2⟩)
    hr (filter_subset _ _) ?_
  intro x hx p hi hl
  obtain ⟨hpr,hpb,hpn,_⟩ := hp p hi
  obtain ⟨u,hu,hbad⟩ := (mem_filter.mp hl).2
  obtain ⟨hy,hyn,hrough⟩ := hq _ ((mem_filter.mp hx).2 u hu)
  have hm : (b+x%p+u)%p = (b+x+u)%p := by
    rw [Nat.add_mod (b+x%p),Nat.add_mod (b+x),Nat.add_mod b (x%p),Nat.mod_mod,Nat.add_mod b x]
  rw [hm] at hbad
  rcases hbad with hd | hd
  · have he := (hy.eq_one_or_self_of_dvd _ (Nat.dvd_of_mod_eq_zero hd)).resolve_left hpr.ne_one
    omega
  exact hpn.not_ge (hrough p hpr ((Nat.modEq_iff_dvd' hyn.le).mp hd))

#print axioms G_one
#print axioms root_sieve
#print axioms fixed_shifts
end
end GN53.Slots.Energy

