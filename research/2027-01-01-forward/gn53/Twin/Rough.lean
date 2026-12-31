import Apply
open Finset GN53.Packets GN53.Packets.Chen GN53.Packets.Slice
open scoped Classical
noncomputable section
namespace GN53.ChenProbe
set_option maxHeartbeats 1800000

def large (n p : ℕ) := (fac n p).toFinset.filter fun b => ¬ light n b
def extra (n p : ℕ) := (large n p).filter fun b => light n ((n-p)/b)

lemma count {k n p : ℕ} (h : p ∈ sift k n) :
    hitsCount n p + (large n p).card = (fac n p).length := by
  have hd := (mem_filter.mp h).2.2.2.1
  have he : ((fac n p).filter (fun b => decide (light n b))).toFinset =
      (fac n p).toFinset.filter (light n) := by
    ext b
    simp
  rw [hitsCount,←List.toFinset_card_of_nodup (hd.filter _),he,large,
    card_filter_add_card_filter_not,List.toFinset_card_of_nodup hd]

lemma prod_le (n : ℕ) (L : List ℕ) (h : ∀ a ∈ L, light n a) :
    L.prod^24 ≤ (n^7)^L.length := by
  induction L with
  | nil => simp
  | cons r t ih =>
    rw [List.prod_cons,mul_pow,List.length_cons,pow_succ' (n^7)]
    exact Nat.mul_le_mul (le_of_lt (h r (by simp))) (ih (fun a ha => h a (by simp [ha])))

lemma big {k n p : ℕ} (hk : 2200 ≤ k) (hn : 2^k ≤ n)
    (h : p ∈ sift k n) (ht : (fac n p).length ≤ 3) : 0 < (large n p).card := by
  by_contra! he
  obtain ⟨hw,_,hq,_⟩ := mem_filter.mp h
  have hp := (mem_Ioc.mp hw).2
  have hall : ∀ a ∈ fac n p, light n a := by
    intro a ha
    by_contra hh
    exact he.not_gt (card_pos.mpr ⟨a,mem_filter.mpr ⟨List.mem_toFinset.mpr ha,hh⟩⟩)
  have hh := prod_le n (fac n p) hall
  rw [fac,Nat.prod_primeFactorsList (by omega : n-p ≠ 0)] at hh
  have h₁ : (n-p)^24 ≤ n^21 := hh.trans (by
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by unfold fac at ht;omega))
  have hd := (arithmetic hk).2.2
  have h₂ := Nat.le_mul_of_pos_left (len k) (show 0<k+1 by omega)
  rw [mul_assoc] at hd
  have h₃ : n^24 ≤ 2^24 * n^21 := by
    have hh' := Nat.pow_le_pow_left (show n ≤ 2*(n-p) by omega) 24
    rw [mul_pow] at hh'
    exact hh'.trans (Nat.mul_le_mul_left _ h₁)
  rw [show n^24=n^3*n^21 by ring] at h₃
  have h₄ : 2^24 < n^3 := by
    refine lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) (by omega : 24 < k))
      (hn.trans (Nat.le_self_pow (by decide) _))
  exact h₃.not_gt (Nat.mul_lt_mul_of_pos_right h₄ (pow_pos (by omega : 0 < n) _))

lemma row {k n p : ℕ} (hk : 2200 ≤ k) (hn : 2^k ≤ n)
    (h : p ∈ sift k n) (hc : ¬ (n-p).Prime) :
    4 ≤ hitsCount n p + 2*(large n p).card + (extra n p).card := by
  have he := count h
  by_cases ht : (fac n p).length ≤ 3
  · have hh := big hk hn h ht
    by_cases h₂ : (fac n p).length ≤ 2
    · obtain ⟨r,b,hr,hb,_,hrb,hq⟩ := split_keep (mem_filter.mpr ⟨h,h₂⟩) hc
      have h₁ : r ∈ fac n p := (Nat.mem_primeFactorsList (n:=n-p) (by rw [hq];exact (Nat.mul_pos hr.pos hb.pos).ne')).mpr
        ⟨hr,by rw [hq];exact dvd_mul_right _ _⟩
      have h₃ : b ∈ fac n p := (Nat.mem_primeFactorsList (n:=n-p) (by rw [hq];exact (Nat.mul_pos hr.pos hb.pos).ne')).mpr
        ⟨hb,by rw [hq];exact dvd_mul_left _ _⟩
      have hu : ¬light n b := by
        intro hl
        obtain ⟨x,hx⟩ := card_pos.mp hh
        obtain ⟨hx',hx''⟩ := mem_filter.mp hx
        have hpr := Nat.prime_of_mem_primeFactorsList (List.mem_toFinset.mp hx')
        have hd := Nat.dvd_of_mem_primeFactorsList (List.mem_toFinset.mp hx')
        rw [hq] at hd
        rcases hpr.dvd_mul.mp hd with hd'|hd'
        · rw [(Nat.prime_dvd_prime_iff_eq hpr hr).mp hd'] at hx''
          exact hx'' ((Nat.pow_le_pow_left hrb.le 24).trans_lt hl)
        rw [(Nat.prime_dvd_prime_iff_eq hpr hb).mp hd'] at hx''
        exact hx'' hl
      have hb' : b ∈ large n p := mem_filter.mpr ⟨List.mem_toFinset.mpr h₃,hu⟩
      by_cases hl : light n r
      · have hx : 0 < (extra n p).card := card_pos.mpr ⟨b,mem_filter.mpr
          ⟨hb',by rw [hq,Nat.mul_div_cancel _ hb.pos]; exact hl⟩⟩
        have hlen : 2 ≤ (fac n p).length := by
          rw [←List.toFinset_card_of_nodup (mem_filter.mp h).2.2.2.1]
          exact one_lt_card.mpr ⟨r,List.mem_toFinset.mpr h₁,b,List.mem_toFinset.mpr h₃,hrb.ne⟩
        omega
      have hh' : 1 < (large n p).card := one_lt_card.mpr
        ⟨r,mem_filter.mpr ⟨List.mem_toFinset.mpr h₁,hl⟩,b,hb',hrb.ne⟩
      omega
    omega
  omega

#print axioms count
#print axioms big
#print axioms row
end GN53.ChenProbe


