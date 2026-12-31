import BridgeWords
import BandDegree
namespace GN53.General.Sparse
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

theorem deleted (C : ℕ → ℕ → Prop) {B d k X D : ℕ} {A E : Finset ℕ}
    (hb : 0 < B) (hk : 0 < k) (hx : 2*k ≤ X)
    (hA : ∀ x ∈ A, X ≤ x ∧ x ≤ 2*X)
    (hn : k * Avg.floorSize B d < (A \ E).card)
    (hD : ∀ x ∈ A \ E, (∑ y ∈ A \ E, edge C x y) ≤ D)
    (hm : k * (32*B*D*d^3) ≤ (A \ E).card) :
    ∃ x : ℕ → ℕ, (∀ i < d, x i ∈ A \ E) ∧
      (∀ i < d, ∀ j < d, i ≠ j → x i ≠ x j ∧ ¬ C (x i) (x j)) ∧
      ∀ r : ℕ, 2*B*d*X+k ≤ r → ∀ f g : ℕ → ℕ,
        (∀ i < d, f i ≤ B ∧ g i ≤ B) → (∃ i < d, f i ≠ g i) →
        k ≤ Nat.dist (Words.word r d x f) (Words.word r d x g) ∧
        Nat.dist (Words.word r d x f) (Words.word r d x g)+k ≤ r := by
  let t := max (Avg.floorSize B d) (32*B*D*d^3-1)
  have h : k*t < (A \ E).card := by
    unfold t
    rcases le_total (32*B*D*d^3-1) (Avg.floorSize B d) with h|h
    · rwa [max_eq_left h]
    rw [max_eq_right h]
    by_cases hz : 32*B*D*d^3=0
    · simpa [hz] using (Nat.zero_le _ |>.trans_lt hn : 0 < (A \ E).card)
    exact (Nat.mul_lt_mul_of_pos_left (by omega) hk).trans_le hm
  have hmap : ∀ x ∈ A \ E, x%k ∈ range k := fun x _ => mem_range.mpr (Nat.mod_lt x hk)
  obtain ⟨u,_,hu⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (n:=t) hmap (by rwa [card_range])
  let Q := (A \ E).filter fun x => x%k=u
  have hs : Q ⊆ A \ E := filter_subset _ _
  have hdeg : ∀ x ∈ Q, (∑ y ∈ Q, edge C x y) ≤ D := fun x hx =>
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => edge_nonneg C _ _)).trans (hD _ (hs hx))
  have hmod (x : ℕ) (hx : x ∈ Q) : x%k=u := (mem_filter.mp hx).2
  have hq : t < Q.card := hu
  obtain ⟨x,hx',hfree,hw⟩ := Avg.average_degree (d:=d) C hb hk hx
    (fun y hy => hA _ (mem_sdiff.mp (hs hy)).1)
    (fun x hx y hy => (hmod x hx).trans (hmod y hy).symm)
    (by unfold t at hq; omega) hdeg (by unfold t at hq; omega)
  refine ⟨x,fun i hi => hs (hx' i hi),hfree,fun r hr => ?_⟩
  apply Words.full_circle hk hw
  convert hr using 1
  ring

theorem right_edge {B d k X Y : ℕ} {x : ℕ → ℕ} (hw : Wide B d k X x)
    (hy : ∀ i < d, x i ≤ Y) (c : ℕ → ℤ) (hc : ∀ i < d, |c i| ≤ (B:ℤ))
    (hne : ∃ i < d, c i ≠ 0) {r : ℕ} (hr : B*d*Y+k ≤ r) (z : ℤ) :
    (k:ℤ) ≤ |(∑ i ∈ range d, c i * x i) + r*z| := by
  by_cases hz : z = 0
  · subst z
    simpa using hw c hc hne _ le_rfl 0
  have h1 := bounded_sum (y:=fun i => (x i:ℤ)) (u:=fun _ => Y) hc
    (fun i hi => by rw [Int.abs_natCast]; exact Int.ofNat_le.mpr (hy i hi))
  simp only [sum_const,card_range,smul_eq_mul] at h1
  have h2 := largemul hz (show (0:ℤ) ≤ r by positivity)
  rw [mul_comm (r:ℤ)]
  rw [mul_assoc B d Y] at hr
  simp only [abs_eq_max_neg] at h1 h2 ⊢
  omega

namespace Band
theorem chain {n z d k D : ℕ} {Q : Finset ℕ}
    (hk : 0 < k) (hz : 0 < z) (hx : 2*k ≤ 4*D)
    (hQ : ∀ x ∈ Q, 4*D < x ∧ x ≤ 5*D)
    (hc : ∀ x ∈ Q, clean n z x)
    (hmod : ∀ x ∈ Q, ∀ y ∈ Q, x%k = y%k)
    (hn : 106496 * 3^d < Q.card) (hm : 128*d^3*(D/z) ≤ Q.card) :
    ∃ x : ℕ → ℕ, (∀ i < d, x i ∈ Q) ∧
      (∀ i < d, ∀ j < d, i ≠ j → x i ≠ x j ∧ Nat.Coprime (n-x i) (n-x j)) ∧
      ∀ r : ℕ, 10*d*D+k ≤ r → ∀ f g : ℕ → ℕ,
        (∀ i < d, f i < 3 ∧ g i < 3) → (∃ i < d, f i ≠ g i) →
        k ≤ Nat.dist (Words.code r d x f) (Words.code r d x g) ∧
        Nat.dist (Words.code r d x f) (Words.code r d x g)+k ≤ r := by
  have hdeg : ∀ u ∈ Q, (∑ y ∈ Q, edge (clash n) u y) ≤ ((2*(D/z):ℕ):ℝ) :=
    fun _ hu => neighbours hz hQ hc hu
  have hsize : Avg.floorSize 2 d < Q.card := hn
  obtain ⟨x,hm',hfree,hw⟩ := Avg.average_degree (clash n) (by decide : 0<2) hk hx
    (fun y hy => by have := hQ y hy; omega) hmod hsize hdeg
    (by convert hm using 1; ring)
  refine ⟨x,hm',?_,?_⟩
  · intro i hi j hj hij
    obtain ⟨he,hh⟩ := hfree i hi j hj hij
    exact ⟨he,not_not.mp hh⟩
  intro r hr
  have he : 2*d*(5*D)+k ≤ r := by convert hr using 1; ring
  have hy (i : ℕ) (hi : i < d) : x i ≤ 5*D := (hQ _ (hm' i hi)).2
  apply Words.bridge (by omega)
  · intro i hi
    have := Nat.le_mul_of_pos_left (5*D) (by omega : 0 < 2*d)
    exact (hy _ hi).trans (by omega)
  · exact fun c hc' hne => right_edge hw hy c hc' hne he

theorem margin {d k D N : ℕ} (hd : d ≤ k) (hk : 0 < k)
    (hx : 2*k ≤ 4*D) (hn : 16*k*D ≤ N) : 10*d*D+k ≤ N := by
  have := Nat.mul_le_mul_right D hd
  nlinarith

#print axioms chain
#print axioms margin
end Band
#print axioms deleted
#print axioms right_edge
end
end GN53.General.Sparse
