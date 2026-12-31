import Core9

/- Small-prime supply theorem for GN53. Selection and gap step use Core9.subsourced
   and the argument of Core9.span_gap with a free depth. -/
namespace GN53.Packets.Compact
open Finset Radial
set_option maxHeartbeats 1400000

def bands (H Y : ℕ) := Nat.log 2 Y + 1 - Nat.log 2 H

def Gaps (k d : ℕ) (p : ℕ → ℕ) := ∀ r ≥ 2^k, ∀ f g : ℕ → ℕ,
    (∀ i < d, f i < 3 ∧ g i < 3) → (∃ i < d, f i ≠ g i) →
    k ≤ Nat.dist (code r d p f) (code r d p g) ∧
    Nat.dist (code r d p f) (code r d p g) + k ≤ r

lemma local_gap {k d L W : ℕ} {A : Finset ℕ} (hk : 0 < k) (ht : 2 ≤ d)
    (hl : 2*d*W+k ≤ L) (hu : k+2*d*(L+W) ≤ 2^k)
    (hs : ∀ u ∈ A, L ≤ u ∧ u < L+W) (hc : k*3^(d-2) < A.card) :
    ∃ p : ℕ → ℕ, (∀ i < d, p i ∈ A) ∧ Gaps k d p := by
  obtain ⟨p,hp,hb,hsep⟩ := subsourced (x:=0) hk ht hl hu (A:=A) (by simpa using hs) hc
  refine ⟨p,hp,?_⟩
  intro r hr
  have hb' : ∀ i < d, p i ≤ r := by
    intro i hi
    have := (hs _ (hp i hi)).2
    have := Nat.le_mul_of_pos_left (L+W) (show 0 < 2*d by omega)
    omega
  apply bridge (lt_of_lt_of_le (by positivity) hr) hb'
  intro c hh he z
  by_cases hz : z=0
  · simpa [hz,shift] using hsep c hh he
  have hsmall := bound_sub (x:=0) (p:=p) (k:=k) (b:=2^k) (by omega) hh
  simp only [shift,Nat.cast_zero,sub_zero] at hsmall
  have hbig : (r:ℤ) ≤ |(r:ℤ)*z| := by
    rw [abs_mul,Nat.abs_cast]
    exact le_mul_of_one_le_right (by positivity) (by rw [abs_eq_max_neg]; omega)
  simp only [abs_eq_max_neg] at hsmall hbig ⊢
  omega

lemma narrow {k d L Y : ℕ} {A : Finset ℕ} (ht : 2 ≤ d) (hd : d ≤ k)
    (hL : 4*k ≤ L) (hy : L ≤ Y) (hY : k+2*k*(4*Y) ≤ 2^k)
    (hs : ∀ u ∈ A, L ≤ u ∧ u < 2*L) (hc : 8*k*(k*3^(d-2)) < A.card) :
    ∃ p : ℕ → ℕ, (∀ i < d, p i ∈ A) ∧ Gaps k d p := by
  let W := L/(8*k)+1
  have hw : 0 < W := Nat.succ_pos _
  have hw' : L < 8*k*W := Nat.lt_mul_div_succ _ (by omega)
  have hw'' : 8*k*W ≤ L+8*k := by
    unfold W
    rw [mul_add,mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
  let f := fun p : ℕ => (p-L)/W
  have hmap : ∀ p ∈ A, f p ∈ range (8*k) := by
    intro p hp
    have := hs p hp
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hw).mpr (by omega))
  obtain ⟨j,hj,hc'⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to (n:=k*3^(d-2))
    hmap (by rw [card_range]; exact hc)
  have hi := Nat.mul_le_mul_right W (mem_range.mp hj : j+1 ≤ 8*k)
  rw [Nat.succ_mul] at hi
  have hl : 2*d*W+k ≤ L+j*W := by
    have := Nat.mul_le_mul_right W hd
    linarith only [this,hL,hw'',Nat.zero_le (j*W)]
  have hu : k+2*d*(L+j*W+W) ≤ 2^k :=
    le_trans (Nat.add_le_add_left (Nat.mul_le_mul (show 2*d ≤ 2*k by omega)
      (show L+j*W+W ≤ 4*Y by omega)) _) hY
  obtain ⟨p,hp,hg⟩ := local_gap (by omega : 0 < k) ht hl hu (A:=A.filter (fun u => f u = j))
    (by
      intro u h
      obtain ⟨ha,he⟩ := mem_filter.mp h
      have := hs u ha
      have h₁ : f u * W ≤ u-L := Nat.div_mul_le_self _ _
      have h₂ : u-L < W*(f u+1) := Nat.lt_mul_div_succ _ hw
      rw [he,mul_add,mul_one,mul_comm W] at h₂
      rw [he] at h₁
      omega) hc'
  exact ⟨p,fun i hi => (mem_filter.mp (hp i hi)).1,hg⟩

theorem small_supply {k n d H Y : ℕ} {A : Finset ℕ} (ht : 2 ≤ d) (hd : d ≤ k)
    (hH : 8*k ≤ H) (hY : k+2*k*(4*Y) ≤ 2^k)
    (hs : ∀ u ∈ A, u.Prime ∧ u ≤ Y ∧ 1 < n-u ∧ (n-u).primeFactorsList.length ≤ 2)
    (hc : H + bands H Y * (2 * (8*k*(k*3^(d-2)))) < A.card) :
    ∃ t ∈ Icc 1 2, ∃ p : ℕ → ℕ,
      (∀ i < d, p i ∈ A ∧ H < p i ∧ p i ≤ Y ∧ (p i).Prime ∧
        1 < n-p i ∧ (n-p i).primeFactorsList.length = t) ∧ Gaps k d p := by
  let B := A.filter (fun u => H < u)
  have hB : bands H Y * (2 * (8*k*(k*3^(d-2)))) < B.card := by
    have hsub : A.filter (fun u => ¬ H < u) ⊆ Icc 1 H := by
      intro u h
      obtain ⟨ha,hb⟩ := mem_filter.mp h
      exact mem_Icc.mpr ⟨(hs u ha).1.pos,by omega⟩
    have := card_le_card hsub
    rw [Nat.card_Icc] at this
    have := card_filter_add_card_filter_not (s:=A) (fun u => H < u)
    unfold B
    omega
  have hmap : ∀ u ∈ B, Nat.log 2 u ∈ Icc (Nat.log 2 H) (Nat.log 2 Y) := by
    intro u hu
    obtain ⟨ha,hb⟩ := mem_filter.mp hu
    exact mem_Icc.mpr ⟨Nat.log_mono_right hb.le, Nat.log_mono_right (hs u ha).2.1⟩
  obtain ⟨s,_,hc'⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (n:=2*(8*k*(k*3^(d-2)))) hmap (by rw [Nat.card_Icc]; exact hB)
  let C := B.filter (fun u => Nat.log 2 u = s)
  let L := 2^s
  have hband (u : ℕ) (hu : u ∈ C) : u ∈ A ∧ H < u ∧ L ≤ u ∧ u < 2*L := by
    obtain ⟨hb,he⟩ := mem_filter.mp hu
    obtain ⟨ha,hh⟩ := mem_filter.mp hb
    have hl := Nat.pow_log_le_self 2 (hs u ha).1.ne_zero
    have hh' := Nat.lt_pow_succ_log_self (by decide : 1 < 2) u
    rw [he,pow_succ,mul_comm] at hh'
    rw [he] at hl
    exact ⟨ha,hh,hl,hh'⟩
  let f := fun u => (n-u).primeFactorsList.length
  have hf : ∀ u ∈ C, f u ∈ Icc 1 2 := by
    intro u hu
    obtain ⟨_,_,hq,hh⟩ := hs u (hband u hu).1
    refine mem_Icc.mpr ⟨?_,hh⟩
    by_contra! h
    have hz : (n-u).primeFactorsList = [] :=
      List.length_eq_zero_iff.mp (by unfold f at h; omega)
    have hprod := Nat.prod_primeFactorsList (show n-u ≠ 0 by omega)
    rw [hz,List.prod_nil] at hprod
    omega
  obtain ⟨t,ht',hc''⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (n:=8*k*(k*3^(d-2))) hf (by rw [Nat.card_Icc]; exact hc')
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < C.card from lt_of_le_of_lt (Nat.zero_le _) hc')
  obtain ⟨ha,hh,hl,hu'⟩ := hband u hu
  obtain ⟨p,hp,hg⟩ := narrow ht hd (by omega : 4*k ≤ L) (hl.trans (hs u ha).2.1)
    hY (A:=C.filter (fun x => f x = t)) (fun x hx => (hband x (mem_filter.mp hx).1).2.2) hc''
  refine ⟨t,ht',p,?_,hg⟩
  intro i hi
  obtain ⟨hc₁,he⟩ := mem_filter.mp (hp i hi)
  obtain ⟨ha₁,hh₁,_⟩ := hband _ hc₁
  obtain ⟨hp₁,hy,hq,_⟩ := hs _ ha₁
  exact ⟨ha₁,hh₁,hy,hp₁,hq,he⟩

lemma count_to_size {k C Y m d : ℕ} (hC : 2*C ≤ k)
    (hc : Y < C*k^2*m)
    (hy : 32*C*k^4*bands (Y/k^3) Y*3^(d-2) ≤ Y) :
    Y/k^3 + bands (Y/k^3) Y * (2 * (8*k*(k*3^(d-2)))) < m := by
  have hh : 2*C*k^2*(Y/k^3) ≤ Y := by
    have := Nat.mul_le_mul_right (Y/k^3) (Nat.mul_le_mul_right (k^2) hC)
    rw [show k*k^2=k^3 by ring] at this
    exact this.trans (Nat.mul_div_le _ _)
  by_contra! he
  have h := Nat.mul_le_mul_left (2*C*k^2) he
  linarith only [h,hh,hy,hc]

#print axioms count_to_size
#print axioms local_gap
#print axioms narrow
#print axioms small_supply
end GN53.Packets.Compact


