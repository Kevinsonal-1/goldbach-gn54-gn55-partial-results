import Price11
namespace Barycenter.BV.Dynamic.Cut
open Finset Real Sifting
noncomputable section
set_option maxHeartbeats 1800000

structure Range (X : Data) (z w : ℕ) (a : ℝ) : Prop where
  ready : Ready X
  pos : 0 < X.D
  start : 10000 ≤ w
  source : From w
  warm : 1000 ≤ log w
  big : w ≤ z
  cut : (z:ℝ) ≤ a
  good : sharp X z.primesLE
  room : log ((w^w:ℕ):ℝ)+4 ≤ (1/1000)*log a

variable {X : Data} {z w : ℕ} {a b : ℝ}

lemma space (h : Range X z w a) :
    scale z.primesLE z ≤ log a + 1 := by
  have hz := h.big
  have hw := h.start
  have hv := scale_cap (x:=z) (S:=z.primesLE) (by omega)
    (fun u hu => h.source u ((by exact_mod_cast hz : (w:ℝ)≤z).trans hu))
    (fun i hi => (h.good.1 i hi).1) (fun i hi => (Nat.mem_primesLE.mp hi).1)
  exact hv.trans (add_le_add_left (Real.log_le_log
    (by exact_mod_cast (show 0<z by omega)) h.cut) _)

lemma full (h : Range X z w a) (ha : 1<a) (hd : 3999/1000*log a ≤ log X.D) :
    97/100*mass0 X z ≤ (∑ i∈stock X z,X.f i) + remain X z.primesLE 1 := by
  refine full_main h.ready h.pos h.start h.source h.warm z.primesLE z 1 0 h.big
    h.good (fun _ hi => (Nat.mem_primesLE.mp hi).1) (by decide) (by decide)
    (fun i _ => Nat.coprime_one_left _) ?_
  rw [Nat.cast_one,log_one]
  linarith only [hd,h.room,space h,log_pos ha]

lemma switched (h : Range X z w a) (hd : 2999/1000*log a ≤ log X.D) :
    (∑ i∈stock X z,X.f i) ≤ mass0 X z * (3624/2948)+remain X z.primesLE 1 := by
  rw [show (3624/2948:ℝ) = 3624/1000/(2948/1000) by norm_num]
  refine shallow_main h.ready h.pos h.start h.source h.warm z.primesLE z 1 0 _
    h.big h.good (fun _ hi => (Nat.mem_primesLE.mp hi).1) (by decide) (by decide)
    (fun i _ => Nat.coprime_one_left _) (by norm_num) (by norm_num) ?_
  rw [Nat.cast_one,log_one]
  linarith only [hd,h.room,space h]

lemma marked (h : Range X z w a) (ha : 1<a) (hd : 3999/1000*log a ≤ log X.D)
    (hb : log b = B*log a) {l : ℕ} (hl : z<l) (lo : a ≤ (l:ℝ)) (hi : (l:ℝ)≤b)
    (hv : l.Prime ∧ (∀ r∈X.B l, r < l ∧ r.Coprime l) ∧ (X.B l).card ≤ 4 ∧ rate X l < 1) :
    onRoot X z l ≤ mass0 X z*(rate X l*(3624/1000/depth a l))+4*remain X z.primesLE l := by
  obtain ⟨hs,hu⟩ := depth_ok ha hb lo hi
  have co := Nat.coprime_one_left l
  have he : onRoot X z l =
      ∑ b ∈ X.B l, actual X z.primesLE (1*l) (join 1 l 0 b co) := by
    unfold onRoot stock actual
    rw [← sum_fiberwise_eq_sum_filter _ (X.B l) (fun x => x%l)]
    exact sum_congr rfl fun b hb => by rw [subpool co (hv.2.1 b hb).1]
  have hc (i : ℕ) (hi : i∈z.primesLE) : (1*l).Coprime i := by
    obtain ⟨h,hp'⟩ := Nat.mem_primesLE.mp hi
    rw [one_mul]
    exact (Nat.coprime_primes hv.1 hp').mpr (by omega)
  have room : log ((1*l:ℕ):ℝ)+log ((w^w:ℕ):ℝ)+(depth a l+1/20)*scale z.primesLE z ≤ log X.D := by
    rw [one_mul]
    have ht : depth a l*log a = 3948/1000*log a-log l := by
      unfold depth D
      rw [sub_mul,div_mul_cancel₀ _ (log_pos ha).ne']
    linarith only [hd,h.room,ht,hu,mul_le_mul_of_nonneg_left (space h)
      (by linarith : 0≤depth a l+1/20)]
  have hh (r : ℕ) (hr : r∈X.B l) :=
    shallow_main h.ready h.pos h.start h.source h.warm z.primesLE z (1*l)
      (join 1 l 0 r co) (depth a l) h.big h.good (fun _ hi => (Nat.mem_primesLE.mp hi).1)
      (by omega) (join_prime co (by decide : Nat.Coprime 0 1) (hv.2.1 r hr).2) hc hs hu room
  have hsum := sum_le_sum hh
  rw [sum_const,nsmul_eq_mul,mul_add,←mul_assoc,base_mul X co] at hsum
  rw [he]
  refine hsum.trans (add_le_add (by unfold mass0; exact (mul_assoc _ _ _).le) ?_)
  rw [one_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hv.2.2.1) (remain_pos X h.ready _ _)

theorem middle_cost (h : Range X z w a) (ha : 1<a) (hd : 3999/1000*log a ≤ log X.D)
    (hl : 100000 ≤ log a) (hb : log b = B*log a) (hb' : 0<b) (hab : a≤b)
    (T : Finset ℕ) (ht : ∀ i∈T,z < i) (lo : ∀ i∈T,a≤(i:ℝ)) (hi : ∀ i∈T,(i:ℝ)≤b)
    (hv : Valid X T) (hg : ∀ i∈T,rate X i ≤ (100001/100000)*(1/(i:ℝ))) :
    (∑ i∈T,onRoot X z i) ≤ mass0 X z*(1332/1000)+remain X (z.primesLE ∪ T) 1 := by
  have hf : From a := fun u hu => h.source u
    ((by exact_mod_cast h.big : (w:ℝ) ≤ z).trans (h.cut.trans hu))
  have hc := bill ha hl hf hb hb' hab T (fun i hi => (hv i hi).1) lo hi _ hg
  refine (sum_le_sum (fun i h' => marked h ha hd hb (ht i h') (lo i h') (hi i h') (hv i h'))).trans ?_
  rw [sum_add_distrib,←mul_sum]
  refine add_le_add (mul_le_mul_of_nonneg_left hc (positive X h.ready h.good.1 1))
    (rem_sum h.ready _ _ ?_)
  exact disjoint_left.mpr fun i h₁ h₂ => (ht i h₂).not_ge (Nat.mem_primesLE.mp h₁).1

#print axioms full
#print axioms switched
#print axioms middle_cost
end
end Barycenter.BV.Dynamic.Cut
