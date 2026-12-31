import Mathlib
/- Partial results for L-goldbach-gn53-balanced-modular-knapsack, desk goldbach.
   Includes GN53.every_block and the optional radial scale construction.
   GN53.reduction requires additional hypotheses. No proof or refutation
   of the universal conjecture is asserted here. -/



namespace GN53
open Finset
set_option maxHeartbeats 1000000

def Affine (p : ℕ → ℕ) (d : ℕ) : Prop :=
  ∀ c : ℕ → ℤ, (∀ i < d, |c i| ≤ 2) → (∑ i ∈ range d, c i) = 0 →
    (∑ i ∈ range d, c i * p i) = 0 → ∀ i < d, c i = 0

lemma branch {A : Finset ℕ} (ha : 1 < A.card) :
    ∃ q : ℕ, 0 < q ∧ (∀ x ∈ A, ∀ y ∈ A, x % q = y % q) ∧
      ∃ x ∈ A, ∃ y ∈ A, x % (q*3) ≠ y % (q*3) := by
  classical
  let P := fun j : ℕ => ∃ x ∈ A, ∃ y ∈ A, x % (3^j) ≠ y % (3^j)
  have hp : ∃ j, P j := by
    obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp ha
    have h : x+y < 3^(x+y) := Nat.lt_pow_self (by decide)
    refine ⟨x+y,x,hx,y,hy,?_⟩
    rwa [Nat.mod_eq_of_lt (show x < 3^(x+y) by omega),
         Nat.mod_eq_of_lt (show y < 3^(x+y) by omega)]
  have h := Nat.find_spec hp
  have h0 : Nat.find hp ≠ 0 := by
    intro he
    rw [he] at h
    obtain ⟨x,_,y,_,hne⟩ := h
    rw [pow_zero] at hne
    omega
  let j := Nat.find hp - 1
  refine ⟨3^j, by positivity, ?_, ?_⟩
  · intro x hx y hy
    by_contra hn
    exact Nat.find_min hp (show j < Nat.find hp by unfold j; omega) ⟨x,hx,y,hy,hn⟩
  · rw [← pow_succ, show j+1 = Nat.find hp by unfold j; omega]
    exact h

lemma cancel_digit {q x a : ℕ} {t : ℤ} (hq : 0 < q)
    (h : x % q = a % q) (hn : x % (q*3) ≠ a % (q*3))
    (ht : |t| ≤ 2) (hd : ((q*3:ℕ):ℤ) ∣ t * ((x:ℤ)-a)) : t = 0 := by
  have hq' : (q:ℤ) ≠ 0 := by omega
  have hsmall : (q:ℤ) ∣ (x:ℤ)-a := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr h.symm)
  have hbig : ¬ ((q*3:ℕ):ℤ) ∣ (x:ℤ)-a := by
    intro h'
    exact hn (Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr h')).symm
  obtain ⟨r,hr⟩ := hsmall
  rw [hr] at hd hbig
  push_cast at hd hbig
  have hr3 : ¬ 3 ∣ r := by
    intro h3
    exact hbig (mul_dvd_mul_left _ h3)
  rw [mul_left_comm] at hd
  have h3 : (3:ℤ) ∣ t*r := (mul_dvd_mul_iff_left hq').mp hd
  have ht3 := ((show Prime (3:ℤ) by norm_num).dvd_or_dvd h3).resolve_right hr3
  rw [abs_le] at ht
  omega

lemma extend {q d x a : ℕ} {p : ℕ → ℕ} (hq : 0 < q)
    (h : x % q = a % q) (hn : x % (q*3) ≠ a % (q*3))
    (hp : ∀ i < d, p i % (q*3) = a % (q*3)) (hi : Affine p d) :
    Affine (Function.update p d x) (d+1) := by
  intro c hc hs hw
  rw [sum_range_succ] at hs hw
  rw [Function.update_self] at hw
  have he : (∑ i ∈ range d, c i * (Function.update p d x i : ℤ)) =
      ∑ i ∈ range d, c i * p i := by
    refine sum_congr rfl fun i hi' => ?_
    rw [Function.update_of_ne (mem_range.mp hi').ne]
  rw [he] at hw
  have hd : ((q*3:ℕ):ℤ) ∣ ∑ i ∈ range d, c i * ((p i:ℤ)-a) := by
    refine dvd_sum fun i hi' => dvd_mul_of_dvd_right ?_ _
    exact Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr (hp i (mem_range.mp hi')).symm)
  have heq : ∑ i ∈ range d, c i * ((p i:ℤ)-a) = -(c d * ((x:ℤ)-a)) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul]
    rw [show ∑ i ∈ range d, c i = -c d by omega,
        show ∑ i ∈ range d, c i * p i = -(c d * (x:ℤ)) by omega]
    ring
  rw [heq, dvd_neg] at hd
  have hz := cancel_digit hq h hn (hc d (by omega)) hd
  simp only [hz, zero_mul, add_zero] at hs hw
  intro i hi'
  by_cases hid : i = d
  · rwa [hid]
  · exact hi c (fun j hj => hc j (by omega)) hs hw i (by omega)

theorem tree (t : ℕ) (A : Finset ℕ) (ha : 3^t < A.card) :
    ∃ p : ℕ → ℕ, (∀ i < t+2, p i ∈ A) ∧ Affine p (t+2) := by
  classical
  induction t generalizing A with
  | zero =>
    obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp ha
    refine ⟨fun i => if i = 0 then x else y, ?_, ?_⟩
    · intro i _
      dsimp only
      split <;> assumption
    · intro c _ hs hw i hi
      simp [sum_range_succ] at hs hw
      have hzero : c 1 = 0 := by
        have hxy : (y:ℤ)-x ≠ 0 := by omega
        apply (mul_eq_zero.mp (show c 1 * ((y:ℤ)-x) = 0 by
          rw [show c 0 = -c 1 by omega] at hw
          linarith)).resolve_right hxy
      interval_cases i <;> omega
  | succ t ih =>
    have h1 : 1 < A.card := lt_of_le_of_lt (Nat.one_le_pow _ _ (by decide)) ha
    obtain ⟨q,hq,hall,x,hx,y,hy,hne⟩ := branch h1
    let f := fun u : ℕ => u/q%3
    have hmap : ∀ u ∈ A, f u ∈ range 3 := fun _ _ => mem_range.mpr (Nat.mod_lt _ (by decide))
    obtain ⟨b,_,hb⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (n := 3^t) hmap (by rw [card_range, mul_comm, ← pow_succ]; exact ha)
    obtain ⟨p,hp,hi⟩ := ih _ hb
    have h0 := hp 0 (by omega)
    have ha0 := (mem_filter.mp h0).1
    have he : ∀ i < t+2, p i % (q*3) = p 0 % (q*3) := by
      intro i h
      obtain ⟨hm,he'⟩ := mem_filter.mp (hp i h)
      rw [Nat.mod_mul, Nat.mod_mul (x:=p 0), hall _ hm _ ha0]
      change p 0 % q + q * f (p i) = p 0 % q + q * f (p 0)
      rw [he', (mem_filter.mp h0).2]
    have hout : ∃ u ∈ A, u % (q*3) ≠ p 0 % (q*3) := by
      by_cases he' : x % (q*3) = p 0 % (q*3)
      · exact ⟨y,hy,fun h => hne (he'.trans h.symm)⟩
      · exact ⟨x,hx,he'⟩
    obtain ⟨u,hu,hout'⟩ := hout
    refine ⟨Function.update p (t+2) u, ?_, extend hq (hall _ hu _ ha0) hout' he hi⟩
    intro i hi'
    by_cases h : i = t+2
    · simpa [h] using hu
    · rw [Function.update_of_ne h]
      exact (mem_filter.mp (hp i (by omega))).1

end GN53
#print axioms GN53.tree


namespace GN53
open Finset
set_option maxHeartbeats 1000000

def Near (n k d x h : ℕ) : Prop :=
  ∃ c z : ℤ, 1 ≤ c ∧ c ≤ 2*(d:ℤ) ∧
    |c*x+n*z| < 4*(d:ℤ)*2^h+k

def Clear (n k d x h : ℕ) : Prop :=
  ∀ c z : ℤ, 1 ≤ c → c ≤ 2*(d:ℤ) → 2*(d:ℤ)*2^h+k ≤ |c*x+n*z|

def Colors (k d : ℕ) :=
  range (k+1) ×ˢ Icc (1:ℤ) (2*d) ×ˢ Icc (-2*(d:ℤ)-2) (2*d+2) ×ˢ
    Icc (-4*(d:ℤ)-k) (4*(d:ℤ)+k) ×ˢ range k

def Label (n k d x : ℕ) (u : ℕ × ℤ × ℤ × ℤ × ℕ) : Prop :=
  let (h,c,z,b,r) := u
  (h = 0 ∨ Clear n k d x h) ∧ (c*x+n*z)/2^h = b ∧ x%k = r

lemma color {n k d x : ℕ} (hk : 0 < k) (hd : 0 < d) (hn : 4*d+k ≤ n)
    (hx : x < n) (hn' : x < 2^k) : ∃ u ∈ Colors k d, Label n k d x u := by
  classical
  have dx : (1:ℤ) ≤ d := by omega
  have xpow : (x:ℤ) < 2^k := by exact_mod_cast hn'
  have htop : Near n k d x k := by
    refine ⟨1,0,le_rfl,by omega,?_⟩
    simp only [one_mul, mul_zero,add_zero, Nat.abs_cast]
    have hw : (0:ℤ) < 2^k := by positivity
    nlinarith
  have hex : ∃ h, Near n k d x h := ⟨k,htop⟩
  let h := Nat.find hex
  have hle : h ≤ k := Nat.find_min' hex htop
  have hs : h = 0 ∨ Clear n k d x h := by
    by_cases hz : h = 0
    · exact Or.inl hz
    right
    intro c z hc hc'
    have he : (2:ℤ)^h = 2^(h-1)*2 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ h)]
    by_contra! hb
    refine Nat.find_min hex (m:=h-1) (show h-1 < h by omega) ⟨c,z,hc,hc',?_⟩
    rw [he] at hb
    linarith
  obtain ⟨c,z,hc,hc',hlt⟩ := (show Near n k d x h from Nat.find_spec hex)
  have hL : 4*(d:ℤ)*2^h+k ≤ 2*(n:ℤ) := by
    rcases hs with h0 | hclear
    · rw [h0,pow_zero,mul_one]
      omega
    · have hh := hclear 1 0 le_rfl (by omega)
      simp only [one_mul,mul_zero,add_zero,Nat.abs_cast] at hh
      linarith
  have hz : |z| ≤ 2*(d:ℤ)+2 := by
    have hzn : |z| * (n:ℤ) ≤ (2*(d:ℤ)+2)*n := by
      have hl := abs_sub (c*x + (n:ℤ)*z) (c*x)
      rw [add_sub_cancel_left, abs_mul, Nat.abs_cast, mul_comm (n:ℤ),
          abs_mul, abs_of_pos (show 0 < c by omega), Nat.abs_cast] at hl
      have hcx := mul_le_mul hc' (show (x:ℤ) ≤ n by omega) (by positivity) (by positivity)
      linarith
    exact le_of_mul_le_mul_right hzn (by omega : (0:ℤ) < n)
  have hw : (0:ℤ) < 2^h := by positivity
  have hk' : (k:ℤ) ≤ k*(2:ℤ)^h := by nlinarith
  rw [abs_lt] at hlt
  refine ⟨(h,c,z,(c*x+n*z)/2^h,x%k),?_,hs,rfl,rfl⟩
  simp only [Colors, mem_product, mem_range, mem_Icc]
  refine ⟨by omega,⟨hc,hc'⟩,?_,⟨?_,?_⟩,Nat.mod_lt _ hk⟩
  · rw [abs_le] at hz
    constructor <;> omega
  · rw [Int.le_ediv_iff_mul_le hw]
    linarith
  · apply le_of_lt
    rw [Int.ediv_lt_iff_lt_mul hw]
    linarith

lemma close {n x y h : ℕ} {c z : ℤ} (hc : 1 ≤ c)
    (he : (c*x+n*z)/2^h = (c*y+n*z)/2^h) :
    |(x:ℤ)-y| < 2^h := by
  have hw : (0:ℤ) < 2^h := by positivity
  have h1 := Int.ediv_mul_le (c*x+n*z) hw.ne'
  have h2 := Int.ediv_mul_le (c*y+n*z) hw.ne'
  have h3 := Int.lt_ediv_add_one_mul_self (c*x+n*z) hw
  have h4 := Int.lt_ediv_add_one_mul_self (c*y+n*z) hw
  rw [he] at h1 h3
  have h5 : c * |(x:ℤ)-y| < 2^h := by
    rw [← abs_of_pos (show 0 < c by omega), ← abs_mul, abs_lt]
    constructor <;> linarith
  exact lt_of_le_of_lt (le_mul_of_one_le_left (abs_nonneg _) hc) h5

def cost (k d : ℕ) := (k+1)*((2*d)*((4*d+5)*((8*d+2*k+1)*k)))

lemma colors_card (k d : ℕ) : (Colors k d).card = cost k d := by
  simp only [Colors, cost, card_product, card_range, Int.card_Icc]
  congr 1
  congr 1
  · omega
  congr 1
  · omega
  congr 1
  omega

end GN53


namespace GN53
open Finset
set_option maxHeartbeats 1000000

def Safe (n k d : ℕ) (p : ℕ → ℕ) : Prop :=
  ∀ c : ℕ → ℤ, (∀ i < d, |c i| ≤ 2) → (∃ i < d, c i ≠ 0) →
    ∀ z : ℤ, (k:ℤ) ≤ |(∑ i ∈ range d, c i * p i) + n*z|

def digit (a : ℕ) : ℤ := if a = 0 then 0 else if a = 1 then 1 else -1
def value (n p a : ℕ) := if a = 0 then 0 else if a = 1 then p else n-p

def code (n d : ℕ) (p f : ℕ → ℕ) :=
  (∑ i ∈ range d, value n (p i) (f i)) % n

lemma code_congr {n d : ℕ} {p : ℕ → ℕ} (hb : ∀ i < d, p i ≤ n) (f : ℕ → ℕ) :
    (∑ i ∈ range d, digit (f i) * p i) ≡ (code n d p f : ℤ) [ZMOD (n:ℤ)] := by
  have hh : (∑ i ∈ range d, digit (f i) * p i) ≡
      (∑ i ∈ range d, (value n (p i) (f i) : ℤ)) [ZMOD (n:ℤ)] := by
    apply Int.ModEq.sum
    intro i hi
    have h := hb _ (mem_range.mp hi)
    unfold digit value
    split_ifs <;> simp [Int.modEq_iff_dvd, Nat.cast_sub h]
  apply hh.trans
  rw [← Nat.cast_sum, Int.natCast_modEq_iff]
  exact (Nat.mod_modEq _ _).symm

lemma circle {a b n k : ℕ} {s : ℤ}
    (hc : s ≡ (a:ℤ)-b [ZMOD (n:ℤ)]) (hs : ∀ z : ℤ, (k:ℤ) ≤ |s+n*z|) :
    k ≤ Nat.dist a b ∧ Nat.dist a b + k ≤ n ∨ n < Nat.dist a b := by
  obtain ⟨z,hz⟩ := Int.modEq_iff_dvd.mp hc
  have h0 := hs z
  have h1 := hs (z+1)
  have h2 := hs (z-1)
  rw [mul_add, mul_one] at h1
  rw [mul_sub, mul_one] at h2
  simp only [abs_eq_max_neg] at h0 h1 h2
  rcases le_total a b with h | h
  · rw [Nat.dist_eq_sub_of_le h]
    omega
  · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le h]
    omega

theorem bridge {n k d : ℕ} {p : ℕ → ℕ} (hn : 0 < n)
    (hb : ∀ i < d, p i ≤ n) (hs : Safe n k d p)
    (f g : ℕ → ℕ) (hfg : ∀ i < d, f i < 3 ∧ g i < 3) (hne : ∃ i < d, f i ≠ g i) :
    k ≤ Nat.dist (code n d p f) (code n d p g) ∧
      Nat.dist (code n d p f) (code n d p g) + k ≤ n := by
  let c := fun i => digit (f i) - digit (g i)
  have hc : ∀ i < d, |c i| ≤ 2 := by
    intro i _
    unfold c digit
    split_ifs <;> norm_num
  have he : ∃ i < d, c i ≠ 0 := by
    obtain ⟨i,hi,he⟩ := hne
    refine ⟨i,hi,?_⟩
    have h := hfg i hi
    unfold c digit
    split_ifs <;> omega
  have hcon := (code_congr hb f).sub (code_congr hb g)
  rw [← sum_sub_distrib] at hcon
  simp only [← sub_mul] at hcon
  refine (circle hcon (hs c hc he)).resolve_right ?_
  have ha : code n d p f < n := Nat.mod_lt _ hn
  have hb' : code n d p g < n := Nat.mod_lt _ hn
  rcases le_total (code n d p f) (code n d p g) with h | h
  · rw [Nat.dist_eq_sub_of_le h]
    omega
  · rw [Nat.dist_comm,Nat.dist_eq_sub_of_le h]
    omega

end GN53

namespace GN53
open Finset
set_option maxHeartbeats 1000000

lemma clear_all {n k d x h : ℕ} (hd : 0 < d) (hx : x < n)
    (hs : Clear n k d x h) {c z : ℤ} (hc : |c| ≤ 2*(d:ℤ))
    (he : ¬ (c = 0 ∧ z = 0)) :
    2*(d:ℤ)*2^h+k ≤ |c*x+n*z| := by
  rw [abs_le] at hc
  rcases lt_trichotomy c 0 with hneg | hz | hpos
  · have h1 := hs (-c) (-z) (by omega) (by omega)
    rwa [neg_mul,mul_neg,← neg_add,abs_neg] at h1
  · have h1 := hs 1 0 le_rfl (by omega)
    have h2 : (1:ℤ) ≤ |z| := by rw [abs_eq_max_neg]; omega
    have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℤ) n)
    rw [hz,zero_mul,zero_add,abs_mul,Nat.abs_cast]
    simp only [one_mul,mul_zero,add_zero,Nat.abs_cast] at h1
    omega
  · exact hs c z (by omega) hc.2

theorem safe_from_band {n k d h x : ℕ} {p : ℕ → ℕ} (hd : 0 < d)
    (hx : x < n) (hs : Clear n k d x h)
    (hclose : ∀ i < d, |(p i:ℤ)-x| < 2^h)
    (hmod : ∀ i < d, p i % k = x % k)
    (ha : Affine p d) : Safe n k d p := by
  intro c hc he z
  let C := ∑ i ∈ range d, c i
  let S := ∑ i ∈ range d, c i * p i
  have hc' : |C| ≤ 2*(d:ℤ) := by
    calc
      _ ≤ ∑ i ∈ range d, |c i| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ range d, (2:ℤ) := sum_le_sum fun i hi => hc i (mem_range.mp hi)
      _ = _ := by simp [mul_comm]
  have her : |S-C*x| ≤ 2*(d:ℤ)*2^h := by
    unfold S C
    rw [sum_mul, ← sum_sub_distrib]
    simp only [← mul_sub]
    calc
      _ ≤ ∑ i ∈ range d, |c i * ((p i:ℤ)-x)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ range d, (2:ℤ)*2^h := by
        refine sum_le_sum fun i hi => ?_
        rw [abs_mul]
        exact mul_le_mul (hc i (mem_range.mp hi)) (hclose i (mem_range.mp hi)).le
          (abs_nonneg _) (by decide)
      _ = _ := by simp; ring
  change (k:ℤ) ≤ |S+n*z|
  by_cases h0 : C = 0 ∧ z = 0
  · have hdv : (k:ℤ) ∣ S := by
      have h1 : S ≡ C*x [ZMOD (k:ℤ)] := by
        unfold S C
        rw [sum_mul]
        refine Int.ModEq.sum fun i hi => Int.ModEq.mul_left _ ?_
        exact Int.natCast_modEq_iff.mpr (hmod i (mem_range.mp hi))
      rw [h0.1,zero_mul,Int.modEq_zero_iff_dvd] at h1
      exact h1
    have hne : S ≠ 0 := by
      intro hz
      obtain ⟨i,hi,hi'⟩ := he
      exact hi' (ha c hc h0.1 hz i hi)
    rw [h0.2,mul_zero,add_zero]
    exact Int.le_of_dvd (abs_pos.mpr hne) (by
      rcases le_total 0 S with h | h
      · rwa [abs_of_nonneg h]
      · rwa [abs_of_nonpos h, dvd_neg])
  · have h1 := clear_all hd hx hs hc' h0
    have h2 := abs_sub (S + (n:ℤ)*z) (S-C*x)
    rw [show S+(n:ℤ)*z-(S-C*x) = C*x+n*z by ring] at h2
    omega

theorem select_safe {n k t : ℕ} (hk : 0 < k) (hn : 4*(t+2)+k ≤ n)
    (A : Finset ℕ) (hb : ∀ x ∈ A, x < n ∧ x < 2^k)
    (ha : cost k (t+2) * 3^t < A.card) :
    ∃ p : ℕ → ℕ, (∀ i < t+2, p i ∈ A) ∧ Safe n k (t+2) p := by
  classical
  have hcol : ∀ x ∈ A, ∃ u ∈ Colors k (t+2), Label n k (t+2) x u :=
    fun x hx => color hk (by omega) hn (hb x hx).1 (hb x hx).2
  choose! u hu hl using hcol
  rw [← colors_card] at ha
  obtain ⟨⟨h,c,z,b,r⟩,hmem,hh⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hu ha
  simp only [Colors,mem_product,mem_range,mem_Icc] at hmem
  let A' := A.filter (fun x => u x = (h,c,z,b,r))
  have hlabel : ∀ x ∈ A', Label n k (t+2) x (h,c,z,b,r) := by
    intro x hx
    obtain ⟨ha',hu'⟩ := mem_filter.mp hx
    rw [← hu']
    exact hl x ha'
  have hcl : ∀ x ∈ A', ∀ y ∈ A', |(x:ℤ)-y| < 2^h := by
    intro x hx y hy
    exact close hmem.2.1.1 ((hlabel x hx).2.1.trans (hlabel y hy).2.1.symm)
  have hpos : h ≠ 0 := by
    intro hz
    have h1 : 1 < A'.card := lt_of_le_of_lt (Nat.one_le_pow _ _ (by decide)) hh
    obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp h1
    have he := hcl x hx y hy
    rw [hz,pow_zero,abs_lt] at he
    omega
  obtain ⟨p,hp,haf⟩ := tree t A' hh
  have hp' : ∀ i < t+2, p i ∈ A := fun i hi => (mem_filter.mp (hp i hi)).1
  have hzero := hp 0 (by omega)
  have hz := hlabel _ hzero
  exact ⟨p,hp',safe_from_band (by omega) (hb _ (hp' 0 (by omega))).1
    (hz.1.resolve_left hpos) (fun i hi => hcl _ (hp i hi) _ hzero)
    (fun i hi => (hlabel _ (hp i hi)).2.2.trans hz.2.2.symm) haf⟩

end GN53
#print axioms GN53.select_safe


namespace GN53
open Finset
def pairs (k n : ℕ) : Finset ℕ :=
  (range (2^k/2)).filter fun x => 5 ≤ x ∧ Nat.Prime x ∧ Nat.Prime (n-x)

def target (k n : ℕ) : Prop :=
  let N : ℕ := 2^k
  let d := k/3
  ∃ p : ℕ → ℕ, (∀ i < d, 5 ≤ p i ∧ p i < N/2 ∧ Nat.Prime (p i) ∧ Nat.Prime (n-p i)) ∧
    let C := fun f : ℕ → ℕ => (∑ i ∈ Finset.range d,
      if f i = 0 then 0 else if f i = 1 then p i else n-p i) % n
    ∀ f g : ℕ → ℕ, (∀ i < d, f i < 3 ∧ g i < 3) → (∃ i < d, f i ≠ g i) →
      k ≤ Nat.dist (C f) (C g) ∧ Nat.dist (C f) (C g) + k ≤ n

lemma linear_bound (k : ℕ) (hk : 20 ≤ k) : 4*(k/3)+k ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ]; omega

def threshold (k : ℕ) := cost k (k/3) * 3^(k/3-2)

theorem from_count {k n : ℕ} (hk : 20 ≤ k) (hn : 2^k ≤ n)
    (ha : threshold k < (pairs k n).card) : target k n := by
  have hb : ∀ x ∈ pairs k n, x < n ∧ x < 2^k := by
    intro x hx
    simp only [pairs,mem_filter,mem_range] at hx
    omega
  have he : k/3-2+2 = k/3 := by omega
  obtain ⟨p,hp,hs⟩ := select_safe (t:=k/3-2) (by omega : 0 < k)
    (n:=n) (by rw [he]; exact (linear_bound k hk).trans hn) _ hb (by rw [he]; exact ha)
  rw [he] at hp hs
  refine ⟨p,?_,bridge (by have := linear_bound k hk; omega)
    (fun i hi => (hb _ (hp i hi)).1.le) hs⟩
  intro i hi
  have h := hp i hi
  simp only [pairs,mem_filter,mem_range] at h
  exact ⟨h.2.1,h.1,h.2.2⟩

theorem reduction (K : ℕ)
    (small : ∀ k ≥ 20, k < K → ∀ n, 2^k ≤ n → n < 2*2^k → Even n → target k n)
    (large : ∀ k ≥ 20, K ≤ k → ∀ n, 2^k ≤ n → n < 2*2^k → Even n →
      threshold k < (pairs k n).card) : (by
  classical
  exact
    ∀ k : ℕ, 20 ≤ k →
      let N : ℕ := 2 ^ k
      ∀ n : ℕ, N ≤ n → n < 2*N → Even n →
        let d := k/3
        ∃ p : ℕ → ℕ, (∀ i < d, 5 ≤ p i ∧ p i < N/2 ∧ Nat.Prime (p i) ∧ Nat.Prime (n-p i)) ∧
          let C := fun f : ℕ → ℕ => (∑ i ∈ Finset.range d,
            if f i = 0 then 0 else if f i = 1 then p i else n-p i) % n
          ∀ f g : ℕ → ℕ, (∀ i < d, f i < 3 ∧ g i < 3) → (∃ i < d, f i ≠ g i) →
            k ≤ Nat.dist (C f) (C g) ∧ Nat.dist (C f) (C g) + k ≤ n) := by
  intro k hk N n hn hn' he
  by_cases h : k < K
  · exact small k hk h n hn hn' he
  · exact from_count hk hn (large k hk (by omega) n hn hn' he)

end GN53
#print axioms GN53.from_count
#print axioms GN53.reduction

namespace GN53
open Finset
set_option maxHeartbeats 1000000

lemma primes_pow {j : ℕ} (hj : 2 ≤ j) :
    2^j ≤ ((2^j : ℕ).primesLE).card * j := by
  rw [Nat.primesLE_card_eq_primeCounting]
  have h4 : 4 ≤ 2^j := by
    exact pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) hj
  have h := Chebyshev.pi_ge_of_four_le h4
  have hl : (0:ℝ) < Real.log ((2^j:ℕ):ℝ) := Real.log_pos (by exact_mod_cast (show 1 < 2^j by omega))
  rw [div_le_iff₀ hl] at h
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, ← mul_assoc] at h
  have hh := le_of_mul_le_mul_right h (Real.log_pos (by norm_num : (1:ℝ)<2))
  exact_mod_cast hh

lemma growth {a : ℕ} (ha : 20 ≤ a) : 256*a ≤ 2^a := by
  induction a, ha using Nat.le_induction with
  | base => decide
  | succ a ha ih => rw [pow_succ]; omega

lemma threshold_bound {a k : ℕ} (ha : 20 ≤ a) (hk : k ≤ 18*a) :
    threshold k ≤ 2^(15*a) := by
  have h := growth ha
  have h1 : cost k (k/3) ≤ 2^a*(2^a*(2^a*(2^a*2^a))) := by
    unfold cost
    exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (Nat.mul_le_mul
      (by omega) (Nat.mul_le_mul (by omega) (by omega))))
  have h2 : 3^(k/3-2) ≤ 2^(10*a) := by
    calc
      _ ≤ 3^(6*a) := pow_le_pow_right₀ (by decide) (by omega)
      _ ≤ _ := by rw [pow_mul, pow_mul]; exact Nat.pow_le_pow_left (by decide) _
  have he : (2^a*(2^a*(2^a*(2^a*2^a))))*2^(10*a) = (2:ℕ)^(15*a) := by
    simp only [← pow_add]
    congr 1
    omega
  exact (Nat.mul_le_mul h1 h2).trans_eq he

def smallPrimes (a : ℕ) := (2^(17*a) : ℕ).primesLE \ range 5
def bigPrimes (a : ℕ) := (2^(18*a) : ℕ).primesLE \ range (4*2^(17*a))

lemma small_many {a : ℕ} (ha : 20 ≤ a) : 2^(16*a) ≤ (smallPrimes a).card := by
  have hh := primes_pow (j:=17*a) (by omega)
  have hp := card_le_card_sdiff_add_card (s:=(2^(17*a) : ℕ).primesLE) (t:=range 5)
  rw [card_range] at hp
  have h1 : 6*(17*a) ≤ 2^a := by have := growth ha; omega
  have h2 : 1 ≤ 2^(16*a) := Nat.one_le_pow _ _ (by decide)
  by_contra! he
  unfold smallPrimes at he
  have h3 : ((2^(17*a):ℕ).primesLE).card < 2^(16*a)*6 := by omega
  have h4 := Nat.mul_lt_mul_of_pos_right h3 (show 0 < 17*a by omega)
  rw [mul_assoc (2^(16*a))] at h4
  have h5 := h4.trans_le (Nat.mul_le_mul_left _ h1)
  rw [← pow_add,show 16*a+a=17*a by omega] at h5
  omega

lemma big_many {a : ℕ} (ha : 20 ≤ a) :
    2^(18*a) ≤ (bigPrimes a).card * (36*a) := by
  have hh := primes_pow (j:=18*a) (by omega)
  have hp := card_le_card_sdiff_add_card (s:=(2^(18*a) : ℕ).primesLE) (t:=range (4*2^(17*a)))
  rw [card_range] at hp
  have h1 : 4*(36*a) ≤ 2^a := by have := growth ha; omega
  have h2 := Nat.mul_le_mul_left (2^(17*a)) h1
  rw [← pow_add,show 17*a+a=18*a by omega] at h2
  have h3 := Nat.mul_le_mul_right (36*a) hp
  rw [add_mul] at h3
  unfold bigPrimes
  nlinarith only [hh,h2,h3]

def valid (n : ℕ) := 20 ≤ Nat.log 2 n ∧ Even n ∧ target (Nat.log 2 n) n

open scoped Classical in
noncomputable def many (a : ℕ) :=
  (range (2*2^(18*a))).filter fun n => 4*2^(17*a) ≤ n ∧ valid n

def fiber (a n : ℕ) :=
  ((smallPrimes a) ×ˢ (bigPrimes a)).filter fun u => u.1+u.2 = n

lemma fiber_info {a n : ℕ} (ha : 20 ≤ a) {u : ℕ × ℕ} (hu : u ∈ fiber a n) :
    u.1 ∈ pairs (Nat.log 2 n) n ∧ n < 2*2^(18*a) ∧ 4*2^(17*a) ≤ n ∧
    20 ≤ Nat.log 2 n ∧ Even n := by
  simp only [fiber,mem_filter,mem_product,smallPrimes,bigPrimes,mem_sdiff,mem_range,
    Nat.mem_primesLE] at hu
  obtain ⟨⟨⟨⟨hp,hpp⟩,hp5⟩,⟨⟨hq,hqq⟩,hq5⟩⟩,he⟩ := hu
  have h1 := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  rw [pow_succ] at h1
  have h2 : (2:ℕ)^20 ≤ 2^(17*a) := pow_le_pow_right₀ (by decide) (by omega)
  have h3 : (2:ℕ)^(17*a) < 2^(18*a) := Nat.pow_lt_pow_right (by decide) (by omega)
  have h4 : 20 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) (by omega)
  refine ⟨?_,by omega,by omega,h4,?_⟩
  · simp only [pairs,mem_filter,mem_range]
    exact ⟨by omega,by omega,hpp,by rwa [show n-u.1=u.2 by omega]⟩
  · rw [← he]
    exact (hpp.odd_of_ne_two (by omega)).add_odd (hqq.odd_of_ne_two (by omega))

lemma fiber_inj {a n : ℕ} :
    Set.InjOn Prod.fst (fiber a n : Set (ℕ × ℕ)) := by
  intro x hx y hy he
  have hx' := (mem_filter.mp hx).2
  have hy' := (mem_filter.mp hy).2
  exact Prod.ext he (by omega)

lemma fiber_bound {a n : ℕ} (ha : 20 ≤ a) (hn : n < 2*2^(18*a)) :
    (fiber a n).card ≤ 2^(15*a) + if n ∈ many a then (smallPrimes a).card else 0 := by
  classical
  split
  · exact le_add_left (card_le_card_of_injOn Prod.fst
      (fun _ h => (mem_product.mp (mem_filter.mp h).1).1) fiber_inj)
  · rename_i hb
    rw [add_zero]
    by_contra! hf
    have hcnt : (fiber a n).card ≤ (pairs (Nat.log 2 n) n).card :=
      card_le_card_of_injOn Prod.fst (fun _ h => (fiber_info ha h).1) fiber_inj
    obtain ⟨u,hu⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hf)
    obtain ⟨_,_,hlo,hk,he⟩ := fiber_info ha hu
    have hn0 : n ≠ 0 := by
      have : 0 < (2:ℕ)^(17*a) := by positivity
      omega
    have hupp : Nat.log 2 n ≤ 18*a := by
      have h1 := Nat.log_lt_of_lt_pow (x:=18*a+1) (b:=2) hn0 (by rw [pow_succ]; omega)
      omega
    exact hb (mem_filter.mpr ⟨mem_range.mpr hn,hlo,hk,he,from_count hk
      (Nat.pow_log_le_self 2 hn0) ((threshold_bound ha hupp).trans_lt (hf.trans_le hcnt))⟩)

end GN53

namespace GN53
open Finset
set_option maxHeartbeats 1000000

theorem count_pairs {a : ℕ} (ha : 20 ≤ a) :
    (smallPrimes a).card * (bigPrimes a).card ≤
      (2*2^(18*a))*2^(15*a) + (many a).card * (smallPrimes a).card := by
  classical
  let U := range (2*2^(18*a))
  have hm : Set.MapsTo (fun u : ℕ × ℕ => u.1+u.2)
      (↑(smallPrimes a ×ˢ bigPrimes a) : Set (ℕ × ℕ)) (U : Set ℕ) := by
    intro u hu
    have hf : u ∈ fiber a (u.1+u.2) := mem_filter.mpr ⟨hu,rfl⟩
    exact mem_range.mpr (fiber_info ha hf).2.1
  have hsum : (smallPrimes a).card * (bigPrimes a).card = ∑ n ∈ U, (fiber a n).card := by
    rw [← card_product]
    exact card_eq_sum_card_fiberwise hm
  have hsub : many a ⊆ U := filter_subset _ _
  rw [hsum]
  refine (sum_le_sum (s:=U) (fun i hi => fiber_bound ha (mem_range.mp hi))).trans ?_
  rw [sum_add_distrib, ← sum_filter, show U.filter (fun n => n ∈ many a) = many a by
    ext n
    exact mem_filter.trans (and_iff_right_of_imp (fun h => hsub h))]
  simp [U]

theorem many_targets {a : ℕ} (ha : 20 ≤ a) : 2^(18*a) ≤ (many a).card * (72*a) := by
  have h1 : 144*a*2^(15*a) ≤ (smallPrimes a).card := by
    have h2 : 144*a ≤ 2^a := by have := growth ha; omega
    have h3 := Nat.mul_le_mul_right (2^(15*a)) h2
    rw [← pow_add,show a+15*a=16*a by omega] at h3
    exact h3.trans (small_many ha)
  have h4 := Nat.mul_le_mul_right (2^(18*a)) h1
  have h5 := Nat.mul_le_mul_left (smallPrimes a).card (big_many ha)
  have h6 := Nat.mul_le_mul_right (36*a) (count_pairs ha)
  have hp : 0 < (smallPrimes a).card := lt_of_lt_of_le (by positivity) (small_many ha)
  apply le_of_mul_le_mul_left _ hp
  nlinarith only [h4,h5,h6]

theorem unbounded (B : ℕ) :
    ∃ k ≥ 20, ∃ n ≥ B, 2^k ≤ n ∧ n < 2*2^k ∧ Even n ∧ target k n := by
  classical
  let a := B+20
  have ha : 20 ≤ a := by unfold a; omega
  have h := many_targets ha
  have hp : 0 < (many a).card := by
    by_contra! he
    rw [show (many a).card = 0 by omega, zero_mul] at h
    exact (by positivity : 0 < (2:ℕ)^(18*a)).not_ge h
  obtain ⟨n,hn⟩ := card_pos.mp hp
  obtain ⟨_,hlo,hk,he,ht⟩ := mem_filter.mp hn
  have hl : 17*a < 2^(17*a) := Nat.lt_two_pow_self
  have hhi := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  rw [pow_succ] at hhi
  exact ⟨Nat.log 2 n,hk,n,by unfold a at *; omega,
    Nat.pow_log_le_self _ (by omega),by omega,he,ht⟩
end GN53
#print axioms GN53.many_targets
#print axioms GN53.unbounded

/-
The splitting argument below adapts Mathlib.NumberTheory.Bertrand,
centralBinom_le_of_no_bertrand_prime (Patrick Stevens, Bolton Bailey,
copyright 2020 Patrick Stevens, Apache 2.0). We retain the large primes.
-/
namespace GN53
open Finset Nat
set_option maxHeartbeats 1000000

def upper (n : ℕ) := (range (2*n+1)).filter fun p => p.Prime ∧ n < p

lemma central_split (n : ℕ) (hn : 2 < n) :
    n.centralBinom ≤ (2*n)^Nat.sqrt (2*n)*4^(2*n/3)*(2*n)^(upper n).card := by
  have hnpos : 0 < n := by omega
  have hpos : 1 ≤ 2*n := by omega
  let S := (range (2*n/3+1)).filter Nat.Prime
  let f := fun x => x ^ n.centralBinom.factorization x
  have hd : Disjoint S (upper n) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    have hh := mem_range.mp (mem_filter.mp hx).1
    have hh' := (mem_filter.mp hy).2.2
    omega
  have heq : (∏ x ∈ S ∪ upper n, f x) = n.centralBinom := by
    refine Eq.trans ?_ n.prod_pow_factorization_centralBinom
    apply Finset.prod_subset
    · intro x hx
      rcases mem_union.mp hx with h | h
      · have hh := mem_range.mp (mem_filter.mp h).1
        exact mem_range.mpr (by omega)
      · exact (mem_filter.mp h).1
    intro x hx hnot
    unfold f
    by_cases hp : x.Prime
    · have hx1 : x ≤ n := by
        by_contra! hh
        exact hnot (mem_union_right _ (mem_filter.mpr ⟨hx,hp,hh⟩))
      have hx2 : 2*n < 3*x := by
        by_contra! hh
        exact hnot (mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega),hp⟩))
      rw [factorization_centralBinom_of_two_mul_self_lt_three_mul hn hx1 hx2, Nat.pow_zero]
    · rw [factorization_eq_zero_of_not_prime _ hp,Nat.pow_zero]
  rw [prod_union hd] at heq
  have hfac : ∀ p, f p ≤ 2*n := fun _ => pow_factorization_choose_le (mul_pos two_pos hnpos)
  rw [← heq]
  refine Nat.mul_le_mul ?_ ?_
  · rw [← Finset.prod_filter_mul_prod_filter_not S (· ≤ Nat.sqrt (2*n))]
    refine Nat.mul_le_mul ?_ ?_
    · refine (Finset.prod_le_prod fun p _ => hfac p).trans ?_
      rw [Finset.prod_const]
      apply pow_right_mono₀ hpos
      have hc : #(Finset.Icc 1 (Nat.sqrt (2*n))) = Nat.sqrt (2*n) := by
        rw [Nat.card_Icc, Nat.add_sub_cancel]
      refine (card_le_card ?_).trans hc.le
      intro x hx
      obtain ⟨h1,h2⟩ := mem_filter.mp hx
      exact mem_Icc.mpr ⟨(mem_filter.mp h1).2.one_lt.le,h2⟩
    · refine le_trans ?_ (primorial_le_four_pow (2*n/3))
      refine (Finset.prod_le_prod fun p hp => (?_ : f p ≤ p)).trans ?_
      · obtain ⟨h1,h2⟩ := mem_filter.mp hp
        refine (pow_right_mono₀ (mem_filter.mp h1).2.one_lt.le ?_).trans (pow_one p).le
        exact Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (not_le.mp h2))
      refine Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _) ?_
      exact fun _ h _ => (mem_filter.mp h).2.one_lt.le
  · simpa using (Finset.prod_le_prod (s:=upper n) (fun p _ => hfac p))

lemma strong_growth {a : ℕ} (ha : 40 ≤ a) : 1024*a ≤ 2^(a-15) := by
  induction a, ha using Nat.le_induction with
  | base => decide
  | succ a ha ih => rw [show a+1-15 = a-15+1 by omega,pow_succ]; omega

lemma upper_card {a k : ℕ} (ha : 40 ≤ a) (hl : 18*a ≤ k) (hu : k < 18*(a+1)) :
    2^k ≤ (upper (2^k)).card * (2*(k+1)) := by
  let N := 2^k
  have h1 : 1024*a ≤ 2^a := (strong_growth ha).trans (pow_le_pow_right₀ (by decide) (by omega))
  have hN : 4 ≤ N := pow_le_pow_right₀ (a:=(2:ℕ)) (by decide) (by omega : 2 ≤ k)
  have h2 := Nat.four_pow_lt_mul_centralBinom N (by omega)
  have h3 := h2.trans_le (Nat.mul_le_mul_left N (central_split N (by omega)))
  have hp : 2*N = 2^(k+1) := by rw [pow_succ,mul_comm]
  have ht : Nat.sqrt (2*N) < 2^(17*a) := by
    rw [Nat.sqrt_lt', hp, ← pow_mul]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have h4 : 6*(k+1)*(2^(17*a)) ≤ N := by
    have h5 : 6*(k+1) ≤ 2^a := by omega
    refine (Nat.mul_le_mul_right _ h5).trans ?_
    rw [← pow_add,show a+17*a=18*a by omega]
    exact pow_le_pow_right₀ (by decide) hl
  have h6 : 6*(k+(k+1)*Nat.sqrt (2*N)) ≤ N := by
    nlinarith only [Nat.mul_le_mul_left (k+1) ht,h4]
  have h7 : 2*N < k + ((k+1)*Nat.sqrt (2*N) + 2*(2*N/3) + (k+1)*(upper N).card) := by
    apply (pow_lt_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp
    rw [pow_mul, show (2:ℕ)^2=4 by decide, pow_add 2 k, pow_add, pow_add 2 ((k+1)*_),
      pow_mul, pow_mul, pow_mul]
    simpa only [hp,show (2:ℕ)^2=4 by decide] using h3
  change N ≤ (upper N).card * (2*(k+1))
  nlinarith only [h6,h7,Nat.div_mul_le_self (2*N) 3]

end GN53

namespace GN53
open Finset
set_option maxHeartbeats 1000000

def high (a k : ℕ) := upper (2^k) \ Icc (2*2^k - 2^(17*a)) (2*2^k)

lemma high_many {a k : ℕ} (ha : 40 ≤ a) (hl : 18*a ≤ k) (hu : k < 18*(a+1)) :
    2^k ≤ (high a k).card * (4*(k+1)) := by
  have h1 := upper_card ha hl hu
  have h2 := card_le_card_sdiff_add_card (s:=upper (2^k)) (t:= Icc (2*2^k-2^(17*a)) (2*2^k))
  rw [Nat.card_Icc] at h2
  have h3 : 1 ≤ 2^(17*a) := Nat.one_le_pow _ _ (by decide)
  have h4 : (upper (2^k)).card ≤ (high a k).card + 2*2^(17*a) := by
    unfold high
    omega
  have h5 : 8*(k+1) ≤ 2^a := by
    have := (strong_growth ha).trans (pow_le_pow_right₀ (by decide) (show a-15 ≤ a by omega))
    omega
  have h6 := Nat.mul_le_mul_right (2^(17*a)) h5
  rw [← pow_add,show a+17*a=18*a by omega] at h6
  have h7 := h6.trans (pow_le_pow_right₀ (by decide) hl)
  nlinarith only [h1,h7,Nat.mul_le_mul_right (4*(k+1)) h4]

open scoped Classical in
noncomputable def successes (k : ℕ) :=
  (range (2*2^k)).filter fun n => 2^k ≤ n ∧ Even n ∧ target k n

def row (a k n : ℕ) :=
  (smallPrimes a ×ˢ high a k).filter fun u => u.1+u.2 = n

lemma row_info {a k n : ℕ} (ha : 40 ≤ a) (hl : 18*a ≤ k)
    {u : ℕ × ℕ} (h : u ∈ row a k n) :
    u.1 ∈ pairs k n ∧ 2^k ≤ n ∧ n < 2*2^k ∧ Even n := by
  simp only [row,smallPrimes,high,upper,mem_filter,mem_product,mem_sdiff,Nat.mem_primesLE,
    mem_range,mem_Icc] at h
  obtain ⟨⟨⟨⟨hp,hpp⟩,hp5⟩,⟨⟨hq,hqq,hqn⟩,hq'⟩⟩,he⟩ := h
  have h1 : 2^(17*a+2) ≤ 2^k := pow_le_pow_right₀ (by decide) (by omega)
  rw [pow_add,show (2:ℕ)^2 = 4 by decide] at h1
  refine ⟨?_,by omega,by omega,?_⟩
  · simp only [pairs,mem_filter,mem_range]
    exact ⟨by omega,by omega,hpp,by rwa [show n-u.1=u.2 by omega]⟩
  · rw [← he]
    exact (hpp.odd_of_ne_two (by omega)).add_odd (hqq.odd_of_ne_two (by omega))

lemma row_bound {a k n : ℕ} (ha : 40 ≤ a) (hl : 18*a ≤ k) :
    (row a k n).card ≤ threshold k + if n ∈ successes k then (smallPrimes a).card else 0 := by
  classical
  have hj : Set.InjOn Prod.fst (row a k n : Set (ℕ × ℕ)) := by
    intro x hx y hy he
    have hx' := (mem_filter.mp hx).2
    have hy' := (mem_filter.mp hy).2
    exact Prod.ext he (by omega)
  split
  · exact le_add_left (card_le_card_of_injOn Prod.fst
      (fun _ h => (mem_product.mp (mem_filter.mp h).1).1) hj)
  · rename_i hb
    rw [add_zero]
    by_contra! hf
    have hcnt : (row a k n).card ≤ (pairs k n).card :=
      card_le_card_of_injOn Prod.fst (fun _ h => (row_info ha hl h).1) hj
    obtain ⟨u,hu⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hf)
    obtain ⟨_,hlo,hhi,he⟩ := row_info ha hl hu
    exact hb (mem_filter.mpr ⟨mem_range.mpr hhi,hlo,he,
      from_count (by omega) hlo (hf.trans_le hcnt)⟩)

theorem block_count {a k : ℕ} (ha : 40 ≤ a) (hl : 18*a ≤ k) :
    (smallPrimes a).card * (high a k).card ≤
      (2*2^k)*threshold k + (successes k).card * (smallPrimes a).card := by
  classical
  let U := range (2*2^k)
  have hm : Set.MapsTo (fun u : ℕ × ℕ => u.1+u.2)
      (↑(smallPrimes a ×ˢ high a k) : Set (ℕ × ℕ)) (U : Set ℕ) := by
    intro u hu
    have hf : u ∈ row a k (u.1+u.2) := mem_filter.mpr ⟨hu,rfl⟩
    exact mem_range.mpr (row_info ha hl hf).2.2.1
  have hsum : (smallPrimes a).card * (high a k).card = ∑ n ∈ U, (row a k n).card := by
    rw [← card_product]
    exact card_eq_sum_card_fiberwise hm
  have hsub : successes k ⊆ U := filter_subset _ _
  rw [hsum]
  refine (sum_le_sum (s:=U) (fun i _ => row_bound (n:=i) ha hl)).trans ?_
  rw [sum_add_distrib, ← sum_filter, show U.filter (fun n => n ∈ successes k) = successes k by
    ext n
    exact mem_filter.trans (and_iff_right_of_imp (fun h => hsub h))]
  simp [U]

theorem every_block (k : ℕ) (hk : 720 ≤ k) :
    2^k ≤ (successes k).card * (8*(k+1)) := by
  let a := k/18
  have ha : 40 ≤ a := by unfold a; omega
  have hl : 18*a ≤ k := by unfold a; omega
  have hu : k < 18*(a+1) := by unfold a; omega
  have h1 : 16*(k+1)*threshold k ≤ (smallPrimes a).card := by
    have h2 : 16*(k+1) ≤ 2^(a-15) := by have := strong_growth ha; omega
    have h3 := Nat.mul_le_mul h2 (threshold_bound (by omega : 20 ≤ a+1) hu.le)
    rw [← pow_add,show a-15+15*(a+1)=16*a by omega] at h3
    exact h3.trans (small_many (by omega))
  have h4 := Nat.mul_le_mul_right (2^k) h1
  have h5 := Nat.mul_le_mul_left (smallPrimes a).card (high_many ha hl hu)
  have h6 := Nat.mul_le_mul_right (4*(k+1)) (block_count ha hl)
  have hp : 0 < (smallPrimes a).card :=
    lt_of_lt_of_le (by positivity) (small_many (by omega : 20 ≤ a))
  apply le_of_mul_le_mul_left _ hp
  nlinarith only [h4,h5,h6]

end GN53
#print axioms GN53.every_block

namespace GN53.Radial
open Finset
open scoped Classical
set_option maxHeartbeats 1500000

def shift (x y : ℕ) : ℤ := (y:ℤ)-x
lemma magnitude (x y : ℕ) : |shift x y| = (Nat.dist x y:ℤ) := by
  unfold shift
  rw [abs_eq_max_neg]
  rcases le_total x y with h|h
  · rw [Nat.dist_eq_sub_of_le h]; omega
  · rw [Nat.dist_comm,Nat.dist_eq_sub_of_le h]; omega

def Raw (k n x t b : ℕ) (p : ℕ → ℕ) : Prop :=
  (∀ i < t, p i ∈ pairs k n) ∧
  2*(∑ i ∈ range t, Nat.dist x (p i))+k ≤ b ∧
  ∀ c : ℕ → ℤ, (∀ i < t, |c i| ≤ 2) → (∃ i < t, c i ≠ 0) →
    (k:ℤ) ≤ |∑ i ∈ range t, c i * shift x (p i)|

def Path (k n x t b : ℕ) : Prop := ∃ p, Raw k n x t b p

lemma bound {k n x t b : ℕ} {p : ℕ → ℕ} (h : Raw k n x t b p) {c : ℕ → ℤ}
    (hc : ∀ i < t, |c i| ≤ 2) :
    |∑ i ∈ range t, c i * shift x (p i)| + k ≤ (b:ℤ) := by
  have he : |∑ i ∈ range t, c i * shift x (p i)| ≤
      2*(∑ i ∈ range t, (Nat.dist x (p i):ℤ)) := by
    rw [mul_sum]
    refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum ?_)
    intro i hi
    rw [abs_mul,magnitude]
    exact mul_le_mul_of_nonneg_right (hc i (mem_range.mp hi)) (by positivity)
  rw [← Nat.cast_sum] at he
  have := h.2.1
  omega

lemma extend {k n x t b b' y : ℕ} (h : Path k n x t b) (hy : y ∈ pairs k n)
    (hl : b ≤ Nat.dist x y) (hu : b + 2*Nat.dist x y ≤ b') : Path k n x (t+1) b' := by
  obtain ⟨p,hp⟩ := h
  let q := Function.update p t y
  have he : ∀ i < t, q i = p i := fun _ hi => Function.update_of_ne hi.ne _ _
  have ht : q t = y := Function.update_self _ _ _
  refine ⟨q,?_,?_,?_⟩
  · intro i hi
    by_cases hit : i=t
    · rwa [hit,ht]
    · rw [he _ (by omega)]
      exact hp.1 _ (by omega)
  · rw [sum_range_succ,ht,show (∑ i ∈ range t, Nat.dist x (q i)) =
        ∑ i ∈ range t, Nat.dist x (p i) from
          sum_congr rfl (fun i hi => by rw [he _ (mem_range.mp hi)])]
    have := hp.2.1
    omega
  · intro c hc hne
    have hc' : ∀ i < t, |c i| ≤ 2 := fun i hi => hc i (by omega)
    rw [sum_range_succ,ht,show (∑ i ∈ range t, c i * shift x (q i)) =
        ∑ i ∈ range t, c i * shift x (p i) from
          sum_congr rfl (fun i hi => by rw [he _ (mem_range.mp hi)])]
    by_cases hz : c t = 0
    · rw [hz,zero_mul,add_zero]
      obtain ⟨i,hi,hi'⟩ := hne
      have hne' : i ≠ t := by intro hit; exact hi' (hit.symm ▸ hz)
      exact hp.2.2 c hc' ⟨i,by omega,hi'⟩
    have hbig : (b:ℤ) ≤ |c t * shift x y| := by
      rw [abs_mul,magnitude]
      exact (show (b:ℤ) ≤ Nat.dist x y by exact_mod_cast hl).trans
        (le_mul_of_one_le_left (by positivity) (by rw [abs_eq_max_neg]; omega))
    have hh := bound hp hc'
    simp only [abs_eq_max_neg] at hh hbig ⊢
    omega

def Hit (k n x l u : ℕ) : Prop :=
  ∃ y ∈ pairs k n, l ≤ Nat.dist x y ∧ Nat.dist x y ≤ u

noncomputable def occupied (k n x : ℕ) (L U : ℕ → ℕ) (m : ℕ) :=
  (range m).filter fun i => Hit k n x (L i) (U i)

noncomputable def missing (k n x : ℕ) (L U : ℕ → ℕ) (m : ℕ) :=
  (range m).filter fun i => ¬ Hit k n x (L i) (U i)

def Ladder (k : ℕ) (L U : ℕ → ℕ) (m : ℕ) : Prop :=
  k ≤ L 0 ∧ ∀ i < m, L i + 2*U i ≤ L (i+1)

lemma widen {k n x t b b' : ℕ} (h : Path k n x t b) (hb : b ≤ b') : Path k n x t b' := by
  obtain ⟨p,hp,hs,ht⟩ := h
  exact ⟨p,hp,hs.trans hb,ht⟩

theorem choose {k n x m t : ℕ} {L U : ℕ → ℕ} (hl : Ladder k L U m)
    (hc : t ≤ (occupied k n x L U m).card) : Path k n x t (L m) := by
  induction m generalizing t with
  | zero =>
    simp [occupied] at hc
    subst t
    exact ⟨fun _ => 0,by simp,by simpa using hl.1,by simp⟩
  | succ m ih =>
    have ha : Ladder k L U m := ⟨hl.1,fun i hi => hl.2 i (by omega)⟩
    have hb := hl.2 m (by omega)
    by_cases hg : t ≤ (occupied k n x L U m).card
    · exact widen (ih ha hg) (by omega)
    have hnot : m ∉ occupied k n x L U m := by simp [occupied]
    have hhit : Hit k n x (L m) (U m) := by
      by_contra hneg
      simp only [occupied,range_add_one,filter_insert,hneg,ite_false] at hc
      exact hg hc
    have he : occupied k n x L U (m+1) = insert m (occupied k n x L U m) := by
      simp only [occupied,range_add_one,filter_insert,hhit,ite_true]
    rw [he,card_insert_of_notMem hnot] at hc
    obtain ⟨y,hy,hlo,hhi⟩ := hhit
    rw [show t=(t-1)+1 by omega]
    exact extend (ih ha (by omega : t-1 ≤ _)) hy hlo (by omega)

lemma partition (k n x : ℕ) (L U : ℕ → ℕ) (m : ℕ) :
    (occupied k n x L U m).card + (missing k n x L U m).card = m := by
  unfold occupied missing
  rw [card_filter_add_card_filter_not,card_range]

end GN53.Radial
#print axioms GN53.Radial.choose

namespace GN53.Radial
open Finset
open scoped Classical
set_option maxHeartbeats 1500000

def Away (n x d b : ℕ) : Prop :=
  ∀ c z : ℤ, |c| ≤ 2*(d:ℤ) → ¬(c=0 ∧ z=0) → (b:ℤ) ≤ |c*x+n*z|

lemma away_between {n x d b : ℕ} (hl : b ≤ x) (hu : 2*d*x+b ≤ n) : Away n x d b := by
  intro c z hc hne
  have hx : (2:ℤ)*d*x+b ≤ n := by exact_mod_cast hu
  have hcx := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℤ) x)
  rw [← Nat.abs_cast x,← abs_mul,Nat.abs_cast] at hcx
  by_cases hz : z=0
  · have hc0 : c ≠ 0 := fun h => hne ⟨h,hz⟩
    rw [hz,mul_zero,add_zero,abs_mul,Nat.abs_cast]
    exact (show (b:ℤ) ≤ x by omega).trans
      (le_mul_of_one_le_left (by positivity) (by rw [abs_eq_max_neg]; omega))
  have hn : (n:ℤ) ≤ |(n:ℤ)*z| := by
    rw [abs_mul,Nat.abs_cast]
    exact le_mul_of_one_le_right (by positivity) (by rw [abs_eq_max_neg]; omega)
  simp only [abs_eq_max_neg] at hn hcx ⊢
  omega

lemma finish {k n d : ℕ} {p : ℕ → ℕ} (hn : 2^k ≤ n) (hd : d=k/3)
    (hp : ∀ i < d, p i ∈ pairs k n) (hs : Safe n k d p) : target k n := by
  subst d
  have hb : ∀ i < k/3, p i ≤ n := by
    intro i hi
    have := mem_range.mp (mem_filter.mp (hp i hi)).1
    omega
  refine ⟨p,?_,bridge (lt_of_lt_of_le (by positivity) hn) hb hs⟩
  intro i hi
  obtain ⟨h1,h2,h3⟩ := mem_filter.mp (hp i hi)
  exact ⟨h2,mem_range.mp h1,h3⟩

theorem zero {k n b : ℕ} (hn : 2^k ≤ n) (hb : b ≤ n)
    (h : Path k n 0 (k/3) b) : target k n := by
  obtain ⟨p,hp⟩ := h
  refine finish hn rfl hp.1 ?_
  intro c hc he z
  by_cases hz : z=0
  · simpa [hz,shift] using hp.2.2 c hc he
  have hsmall := bound hp hc
  simp only [shift,Nat.cast_zero,sub_zero] at hsmall
  have hbig : (n:ℤ) ≤ |(n:ℤ)*z| := by
    rw [abs_mul,Nat.abs_cast]
    exact le_mul_of_one_le_right (by positivity) (by rw [abs_eq_max_neg]; omega)
  simp only [abs_eq_max_neg] at hsmall hbig ⊢
  omega

theorem pivot {k n x b t : ℕ} (hn : 2^k ≤ n) (ht : t+1=k/3) (hx : x ∈ pairs k n)
    (ha : Away n x (t+1) b) (h : Path k n x t b) : target k n := by
  obtain ⟨p,hp⟩ := h
  let q := Function.update p t x
  have he : ∀ i < t, q i = p i := fun _ hi => Function.update_of_ne hi.ne _ _
  have hq : q t = x := Function.update_self _ _ _
  refine finish (p:=q) hn ht ?_ ?_
  · intro i hi
    by_cases hit : i=t
    · rwa [hit,hq]
    · rw [he _ (by omega)]
      exact hp.1 _ (by omega)
  intro c hc hne z
  have hc' : ∀ i < t, |c i| ≤ 2 := fun i hi => hc i (by omega)
  let C := ∑ i ∈ range (t+1), c i
  have hC : |C| ≤ 2*((t+1:ℕ):ℤ) := by
    refine le_trans (abs_sum_le_sum_abs _ _) ?_
    exact (sum_le_sum (g:=fun _ => (2:ℤ)) (fun i hi => hc i (mem_range.mp hi))).trans
      (by simp [mul_comm])
  have hsum : (∑ i ∈ range (t+1), c i * q i) + n*z =
      (∑ i ∈ range t, c i * shift x (p i)) + (C*x+n*z) := by
    unfold C shift
    rw [sum_range_succ,sum_range_succ,show (∑ i ∈ range t, c i * q i) =
        ∑ i ∈ range t, c i * p i from
          sum_congr rfl (fun i hi => by rw [he _ (mem_range.mp hi)]),hq]
    simp only [mul_sub,sum_sub_distrib,← sum_mul]
    ring
  rw [hsum]
  by_cases hz : C=0 ∧ z=0
  · rw [hz.1,hz.2,zero_mul,mul_zero,add_zero,add_zero]
    apply hp.2.2 c hc'
    by_contra! hnz
    have hz' := hz.1
    unfold C at hz'
    rw [sum_range_succ,sum_eq_zero (fun i hi => hnz i (mem_range.mp hi)),zero_add] at hz'
    obtain ⟨j,hj,hj'⟩ := hne
    by_cases hjt : j=t
    · exact hj' (hjt.symm ▸ hz')
    exact hj' (hnz j (by omega))
  have hbig := ha C z hC hz
  have hsmall := bound hp hc'
  simp only [abs_eq_max_neg] at hbig hsmall ⊢
  omega

theorem forced {k n m : ℕ} (hn : 2^k ≤ n) {L U : ℕ → ℕ} (hl : Ladder k L U m)
    (hb : L m ≤ n) (hf : ¬target k n) :
    m+1 ≤ k/3 + (missing k n 0 L U m).card := by
  have hlt : (occupied k n 0 L U m).card < k/3 :=
    lt_of_not_ge (fun h => hf (zero hn hb (choose hl h)))
  have := partition k n 0 L U m
  omega

theorem forced_pivot {k n m x : ℕ} (hk : 20 ≤ k) (hn : 2^k ≤ n) {L U : ℕ → ℕ}
    (hl : Ladder k L U m) (hx : x ∈ pairs k n) (ha : Away n x (k/3) (L m))
    (hf : ¬target k n) : m+2 ≤ k/3 + (missing k n x L U m).card := by
  have ht : k/3-1+1=k/3 := by omega
  have hlt : (occupied k n x L U m).card < k/3-1 :=
    lt_of_not_ge (fun h => hf (pivot hn ht hx (by rw [ht]; exact ha) (choose hl h)))
  have := partition k n x L U m
  omega
end GN53.Radial
#print axioms GN53.Radial.forced
#print axioms GN53.Radial.forced_pivot

namespace GN53.Radial
open Finset
open scoped Classical
set_option maxHeartbeats 1200000

def base (s i : ℕ) := s*5^i
def top (s i : ℕ) := 2*base s i

lemma five {k s : ℕ} (hs : k ≤ s) (m : ℕ) : Ladder k (base s) (top s) m := by
  refine ⟨by simpa [base],?_⟩
  intro i _
  unfold top base
  rw [pow_succ,← mul_assoc s (5^i) 5]
  omega

lemma base_mono (s : ℕ) : Monotone (base s) :=
  fun _ _ h => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)

lemma separated {s i j : ℕ} (hs : 0 < s) (h : i < j) : top s i < base s j := by
  apply lt_of_lt_of_le _ (base_mono s h)
  have hp : 0 < s*5^i := by positivity
  unfold top base
  rw [pow_succ,← mul_assoc s (5^i) 5]
  omega

lemma headroom {k : ℕ} (hk : 120 ≤ k) : base k (6*(k/15)) ≤ 2^k := by
  have hg : ∀ a : ℕ, 8 ≤ a → 15*(a+1) ≤ 2^a := by
    intro a ha
    induction a,ha using Nat.le_induction with
    | base => decide
    | succ a ha ih => rw [pow_succ 2 a]; omega
  let a := k/15
  have h1 : k ≤ 2^a := le_trans (by unfold a; omega) (hg a (by unfold a; omega))
  have h2 : 5^(6*a) ≤ (2:ℕ)^(14*a) := by
    rw [pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  refine (Nat.mul_le_mul h1 h2).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold a; omega)

theorem forced_many {k n : ℕ} (hk : 120 ≤ k) (hn : 2^k ≤ n) (hf : ¬target k n) :
    6*(k/15)+1-k/3 ≤ (missing k n 0 (base k) (top k) (6*(k/15))).card ∧
    k/15 ≤ (missing k n 0 (base k) (top k) (6*(k/15))).card + 3 := by
  have := forced hn (five le_rfl _) ((headroom hk).trans hn) hf
  omega

/-- The shorter family lies below the small-prime cutoff of the dyadic census. -/
def length (a : ℕ) := 6*a+a/2

lemma small_range {a k : ℕ} (ha : 40 ≤ a) (hu : k < 18*(a+1)) :
    base k (length a) ≤ 2^(17*a) := by
  have h1 : k ≤ 2^a := (show k ≤ 2^(a-15) by have := strong_growth ha; omega).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  have h2 : 5^(6*a) ≤ (2:ℕ)^(14*a) := by
    rw [pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have h3 : 5^(a/2) ≤ (2:ℕ)^(3*(a/2)) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  unfold base length
  rw [pow_add]
  refine (Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h3)).trans ?_
  rw [← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma inside {a k i : ℕ} (ha : 40 ≤ a) (hl : 18*a ≤ k) (hu : k < 18*(a+1))
    (hi : i < length a) : top k i ≤ 2^(17*a) :=
  le_trans (separated (by omega : 0 < k) hi).le (small_range ha hu)

lemma small_forced {a k n : ℕ} (ha : 40 ≤ a) (hl : 18*a ≤ k) (hu : k < 18*(a+1))
    (hn : 2^k ≤ n) (hf : ¬target k n) :
    a/2 ≤ (missing k n 0 (base k) (top k) (length a)).card + 4 := by
  have hb := (small_range ha hu).trans ((Nat.pow_le_pow_right (by decide) (by omega : 17*a ≤ k)).trans hn)
  have h := forced hn (five le_rfl _) hb hf
  unfold length at *
  omega
end GN53.Radial
#print axioms GN53.Radial.forced_many
#print axioms GN53.Radial.small_forced

namespace GN53.Radial
open Finset
open scoped Classical
set_option maxHeartbeats 1200000

noncomputable def rows (k i : ℕ) :=
  (range (2*2^k)).filter fun n => 2^k ≤ n ∧ Even n ∧ Hit k n 0 (base k i) (top k i)

lemma first_choice {a k i : ℕ} (ha : 40 ≤ a) (hl : 18*a ≤ k) (hu : k < 18*(a+1))
    (hi : i < length a) : ∃ p ∈ smallPrimes a, base k i < p ∧ p ≤ top k i := by
  have h0 : k ≤ base k i := Nat.le_mul_of_pos_right _ (by positivity)
  obtain ⟨p,hp,hlo,hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (base k i) (by omega)
  have htop : p ≤ top k i := hhi
  refine ⟨p,?_,hlo,htop⟩
  simp only [smallPrimes,mem_sdiff,Nat.mem_primesLE,mem_range]
  exact ⟨⟨htop.trans (inside ha hl hu hi),hp⟩,by omega⟩

theorem many_hits {a k i : ℕ} (ha : 40 ≤ a) (hl : 18*a ≤ k) (hu : k < 18*(a+1))
    (hi : i < length a) : 2^k ≤ (rows k i).card * (4*(k+1)) := by
  obtain ⟨p,hp,hlo,hhi⟩ := first_choice ha hl hu hi
  have hc : (high a k).card ≤ (rows k i).card := by
    apply card_le_card_of_injOn (fun q => p+q)
    · intro q hq
      have hmem : (p,q) ∈ row a k (p+q) :=
        mem_filter.mpr ⟨mem_product.mpr ⟨hp,hq⟩,rfl⟩
      obtain ⟨h1,h2,h3,h4⟩ := row_info ha hl hmem
      have hd : Nat.dist 0 p = p := by rw [Nat.dist_eq_sub_of_le (Nat.zero_le _),Nat.sub_zero]
      exact mem_filter.mpr ⟨mem_range.mpr h3,h2,h4,p,h1,by omega,by omega⟩
    · intro u _ v _ h
      exact Nat.add_left_cancel h
  exact (high_many ha hl hu).trans (Nat.mul_le_mul_right _ hc)

theorem total_hits {a k : ℕ} (ha : 40 ≤ a) (hl : 18*a ≤ k) (hu : k < 18*(a+1)) :
    length a * 2^k ≤ (∑ i ∈ range (length a), (rows k i).card) * (4*(k+1)) := by
  rw [sum_mul]
  exact le_trans (by simp : length a * 2^k ≤ ∑ _ ∈ range (length a), (2:ℕ)^k)
    (sum_le_sum (fun _ hi => many_hits ha hl hu (mem_range.mp hi)))

/-- Every possible failing row lies in an intersection of translated prime exclusions. -/
theorem forbidden_shifts {a k n : ℕ} (ha : 40 ≤ a) (hl : 18*a ≤ k) (hu : k < 18*(a+1))
    (hn : 2^k ≤ n) (hf : ¬target k n) :
    ∃ I ⊆ range (length a), a/2 ≤ I.card+4 ∧
      ∀ i ∈ I, ∀ p ∈ smallPrimes a, base k i ≤ p → p ≤ top k i → ¬(n-p).Prime := by
  refine ⟨missing k n 0 (base k) (top k) (length a),filter_subset _ _,
    small_forced ha hl hu hn hf,?_⟩
  intro i hi p hp hp1 hp2 hq
  simp only [smallPrimes,mem_sdiff,Nat.mem_primesLE,mem_range] at hp
  have h1 : 2^(17*a+2) ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_add,show (2:ℕ)^2 = 4 by decide] at h1
  have hp' : p ∈ pairs k n :=
    mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,hp.1.2,hq⟩
  have hd : Nat.dist 0 p = p := by rw [Nat.dist_eq_sub_of_le (Nat.zero_le _),Nat.sub_zero]
  exact (mem_filter.mp hi).2 ⟨p,hp',by omega,by omega⟩
end GN53.Radial
#print axioms GN53.Radial.many_hits
#print axioms GN53.Radial.total_hits
#print axioms GN53.Radial.forbidden_shifts

namespace GN53.Radial
open Finset
open scoped Classical
set_option maxHeartbeats 1200000

def Pack (P : Finset ℕ) : Prop := ∀ u ∈ P, ∀ v ∈ P, u < v → 3*u ≤ v
def Covers (S C : Finset ℕ) : Prop := ∀ v ∈ S, ∃ u ∈ C, u ≤ v ∧ v < 3*u

/-- Repeatedly take the smallest distance, then erase its half-open triple interval. -/
lemma greedy_cover (S : Finset ℕ) (hs : ∀ u ∈ S, 0 < u) :
    ∃ P ⊆ S, Pack P ∧ Covers S P := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases he : S.Nonempty
    · let u := S.min' he
      have hu : u ∈ S := S.min'_mem he
      have hpos := hs u hu
      let T := S.filter fun v => 3*u ≤ v
      have hT : T ⊆ S := filter_subset _ _
      have hne : u ∉ T := fun h => by have := (mem_filter.mp h).2; omega
      obtain ⟨P,hp,hpack,hcov⟩ := ih T ⟨hT,fun h => hne (h hu)⟩
        (fun v hv => hs v (hT hv))
      refine ⟨insert u P,insert_subset hu (hp.trans hT),?_,?_⟩
      · intro a ha b hb hab
        rcases mem_insert.mp ha with rfl|ha
        · rcases mem_insert.mp hb with heq|hb
          · omega
          exact (mem_filter.mp (hp hb)).2
        · rcases mem_insert.mp hb with heq|hb
          · have := (mem_filter.mp (hp ha)).2
            omega
          exact hpack _ ha _ hb hab
      · intro v hv
        by_cases hv' : 3*u ≤ v
        · obtain ⟨w,hw,hvw⟩ := hcov v (mem_filter.mpr ⟨hv,hv'⟩)
          exact ⟨w,mem_insert_of_mem hw,hvw⟩
        exact ⟨u,mem_insert_self _ _,S.min'_le v hv,by omega⟩
    · rw [not_nonempty_iff_eq_empty.mp he]
      exact ⟨∅,by simp,by simp [Pack],by simp [Covers]⟩

lemma dual {P S C : Finset ℕ} (hp : P ⊆ S) (ha : Pack P) (hc : Covers S C) :
    P.card ≤ C.card := by
  have h : ∀ v ∈ P, ∃ u ∈ C, u ≤ v ∧ v < 3*u := fun v hv => hc v (hp hv)
  choose! f hf hle using h
  apply card_le_card_of_injOn f (fun _ hv => hf _ hv)
  intro a ha' b hb' he
  have h1 := hle a ha'
  have h2 := hle b hb'
  rcases lt_trichotomy a b with hlt|heq|hgt
  · have := ha a ha' b hb' hlt
    omega
  · exact heq
  · have := ha b hb' a ha' hgt
    omega

theorem exact_obstruction {S : Finset ℕ} {t : ℕ} (hs : ∀ u ∈ S, 0 < u) :
    (¬ ∃ P ⊆ S, Pack P ∧ t ≤ P.card) ↔ ∃ C ⊆ S, Covers S C ∧ C.card < t := by
  constructor
  · intro h
    obtain ⟨P,hp,ha,hc⟩ := greedy_cover S hs
    exact ⟨P,hp,hc,lt_of_not_ge (fun ht => h ⟨P,hp,ha,ht⟩)⟩
  · rintro ⟨C,_,hc,ht⟩ ⟨P,hp,ha,hP⟩
    exact ht.not_ge (hP.trans (dual hp ha hc))

def radii (k n x b : ℕ) :=
  ((pairs k n).image (Nat.dist x)).filter (fun u => k ≤ u ∧ 3*u ≤ b)

lemma pack_path {k n x b : ℕ} {P : Finset ℕ} (hb : k ≤ b)
    (hp : P ⊆ radii k n x b) (ha : Pack P) : Path k n x P.card b := by
  induction P using Finset.strongInductionOn generalizing b with
  | _ P ih =>
    by_cases he : P.Nonempty
    · let v := P.max' he
      have hv : v ∈ P := P.max'_mem he
      obtain ⟨hi,hlo,hhi⟩ := mem_filter.mp (hp hv)
      obtain ⟨y,hy,heq⟩ := mem_image.mp hi
      have hs : P.erase v ⊆ radii k n x v := by
        intro u hu
        obtain ⟨hne,hu'⟩ := mem_erase.mp hu
        obtain ⟨hi',hl,_⟩ := mem_filter.mp (hp hu')
        exact mem_filter.mpr ⟨hi',hl,ha _ hu' _ hv (lt_of_le_of_ne (P.le_max' _ hu') hne)⟩
      have ha' : Pack (P.erase v) :=
        fun i h j h' => ha i (mem_of_mem_erase h) j (mem_of_mem_erase h')
      have h := ih (P.erase v) (erase_ssubset hv) hlo hs ha'
      have h' := extend (b':=b) h hy (by omega) (by omega)
      rwa [card_erase_add_one hv] at h'
    · rw [not_nonempty_iff_eq_empty.mp he,card_empty]
      exact ⟨fun _ => 0,by simp,by simpa using hb,by simp⟩

lemma packed {k n x b t : ℕ} (hk : 0 < k) (hb : k ≤ b)
    (h : ¬ ∃ C ⊆ radii k n x b, Covers (radii k n x b) C ∧ C.card < t) :
    Path k n x t b := by
  have hs : ∀ u ∈ radii k n x b, 0 < u := fun _ hu => hk.trans_le (mem_filter.mp hu).2.1
  obtain ⟨P,hp,ha,ht⟩ := not_not.mp (mt (exact_obstruction hs).mp h)
  obtain ⟨T,hT,hcard⟩ := exists_subset_card_eq ht
  have hh := pack_path hb (hT.trans hp) (fun a h1 b h2 => ha a (hT h1) b (hT h2))
  rwa [hcard] at hh

theorem concentrated {k n : ℕ} (hk : 20 ≤ k) (hn : 2^k ≤ n) (hf : ¬target k n) :
    (∃ C ⊆ radii k n 0 n, Covers (radii k n 0 n) C ∧ C.card < k/3) ∧
    (∀ x ∈ pairs k n, ∀ b, k ≤ b → Away n x (k/3) b →
      ∃ C ⊆ radii k n x b, Covers (radii k n x b) C ∧ C.card < k/3-1) := by
  constructor
  · by_contra h
    exact hf (zero hn le_rfl (packed (by omega) (by have := linear_bound _ hk; omega) h))
  intro x hx b hb haway
  by_contra h
  have ht : k/3-1+1=k/3 := by omega
  exact hf (pivot hn ht hx (by rw [ht]; exact haway) (packed (by omega) hb h))

end GN53.Radial
#print axioms GN53.Radial.exact_obstruction
#print axioms GN53.Radial.concentrated

namespace GN53.Prefix
open Finset
open scoped Classical
set_option maxHeartbeats 1500000
lemma square_growth {a : ℕ} (ha : 8 ≤ a) : a^2 ≤ (2:ℕ)^a := by
  induction a,ha using Nat.le_induction with
  | base => decide
  | succ a ha ih =>
    rw [pow_succ 2 a]
    nlinarith

lemma pi_upper {a j : ℕ} (ha : 8 ≤ a) (hj : a ≤ j) :
    ((2^j:ℕ).primesLE).card*a ≤ 5*2^j := by
  have h1 : (1:ℝ) < 2^j := one_lt_pow₀ (by norm_num) (by omega)
  have h2 := Chebyshev.pi_le_log4_mul_div h1
  rw [show (2:ℝ)^j = ((2^j:ℕ):ℝ) by push_cast; rfl,Nat.floor_natCast] at h2
  push_cast at h2
  rw [Real.log_sqrt (by positivity),Real.log_pow,show (4:ℝ)=2^2 by norm_num,Real.log_pow] at h2
  push_cast at h2
  have h3 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hj0 : (0:ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hj2 : (j:ℝ)^2 ≤ 2^j := by exact_mod_cast square_growth (by omega : 8 ≤ j)
  have hs := Real.sq_sqrt (by positivity : (0:ℝ) ≤ 2^j)
  have he : 2*Real.log 2 * 2^j / ((j:ℝ)*Real.log 2/2) * j = 4*2^j := by
    field_simp
    ring
  have h4 := mul_le_mul_of_nonneg_right h2 hj0.le
  rw [add_mul,he] at h4
  have h5 : Real.sqrt (2^j) * j ≤ (2:ℝ)^j := by
    nlinarith [sq_nonneg (Real.sqrt (2^j)-(j:ℝ))]
  rw [Nat.primesLE_card_eq_primeCounting]
  have ht : (((2^j:ℕ).primeCounting):ℝ)*j ≤ 5*2^j := by linarith
  exact (Nat.mul_le_mul_left _ hj).trans (by exact_mod_cast ht)

def remain (H u : ℕ) := (Nat.primesLE H).filter fun p => (2*u-p).Prime

lemma shift_total (H : ℕ) :
    (∑ u ∈ Ico H (2*H), (remain H u).card) ≤ (Nat.primesLE (4*H)).card^2 := by
  let A := ((Ico H (2*H)) ×ˢ (Nat.primesLE H)).filter fun v => (2*v.1-v.2).Prime
  have he : A.card = ∑ u ∈ Ico H (2*H), (remain H u).card := by
    have hm : Set.MapsTo Prod.fst (↑A : Set (ℕ × ℕ)) (Ico H (2*H) : Set ℕ) :=
      fun _ h => (mem_product.mp (mem_filter.mp h).1).1
    rw [card_eq_sum_card_fiberwise hm]
    refine sum_congr rfl ?_
    intro u hu
    have eq : (A.filter fun v => v.1 = u) = (remain H u).image (fun p => (u,p)) := by
      ext ⟨x,p⟩
      simp [A,remain]
      aesop
    rw [eq,card_image_of_injective _ (by intro x y h; simpa using h)]
  rw [← he,sq,← card_product]
  apply card_le_card_of_injOn (fun v => (v.2,2*v.1-v.2))
  · intro v hv
    obtain ⟨hv',hp⟩ := mem_filter.mp hv
    obtain ⟨hu,hp'⟩ := mem_product.mp hv'
    have := mem_Ico.mp hu
    exact mem_product.mpr ⟨Nat.primesLE_mono (by omega) hp',Nat.mem_primesLE.mpr ⟨by dsimp; omega,hp⟩⟩
  · rintro ⟨u,p⟩ hu ⟨v,q⟩ hv heq
    simp only [A,SetLike.mem_coe,mem_filter,mem_product,mem_Ico,Nat.mem_primesLE,
      Prod.mk.injEq] at hu hv heq
    exact Prod.ext (by dsimp; omega) (by dsimp; omega)

lemma good_shift {a c : ℕ} (ha : 400*2^c ≤ a) :
    ∃ u ∈ Ico (2^(a+c)) (2*2^(a+c)), (remain (2^(a+c)) u).card*a ≤ 2^a := by
  have ha8 : 8 ≤ a := by have h := Nat.one_le_pow c 2 (by decide); omega
  let H := 2^(a+c)
  have hh : 4*H = 2^(a+c+2) := by unfold H; rw [pow_add 2 (a+c) 2]; omega
  have hu : (Nat.primesLE (4*H)).card*a ≤ 20*H := by
    have h := pi_upper ha8 (by omega : a ≤ a+c+2)
    rw [← hh] at h
    omega
  have ht : (∑ u ∈ Ico H (2*H), (remain H u).card)*a^2 ≤ (20*H)^2 := by
    refine (Nat.mul_le_mul_right _ (shift_total H)).trans ?_
    rw [← mul_pow]
    exact Nat.pow_le_pow_left hu 2
  have he : (20*H)^2 ≤ H*2^a*a := by
    calc
      _ = H*2^a*(400*2^c) := by unfold H; rw [pow_add]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ ha
  have hpos : 0 < H := by unfold H; positivity
  apply exists_le_of_sum_le (s:=Ico H (2*H)) (f:=fun u => (remain H u).card*a)
    (g:=fun _ => 2^a) (by exact ⟨H,mem_Ico.mpr ⟨le_rfl,by omega⟩⟩)
  rw [← sum_mul,sum_const,Nat.card_Ico,show 2*H-H = H by omega,smul_eq_mul]
  apply le_of_mul_le_mul_right _ (by omega : 0 < a)
  rw [mul_assoc,← sq]
  exact ht.trans he
#print axioms good_shift

def slots (a : ℕ) := Nat.primesLE (2^(2*a)) \ Nat.primesLE (2^a)

lemma enough {a : ℕ} (ha : 20 ≤ a) : 2^a ≤ (slots a).card := by
  have h := primes_pow (j:=2*a) (by omega)
  have h1 : (2*2^a)*(2*a) ≤ 2^(2*a) := by
    rw [two_mul a,pow_add]
    have h2 : 4*a ≤ 2^a := by have := growth ha; omega
    calc
      _ = 2^a*(4*a) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h2
  have h2 := le_of_mul_le_mul_right (h1.trans h) (by omega : 0 < 2*a)
  have h3 := card_le_card_sdiff_add_card (s:=Nat.primesLE (2^(2*a))) (t:=Nat.primesLE (2^a))
  have h4 : (Nat.primesLE (2^a)).card ≤ 2^a := by
    refine le_trans (card_le_card (t:=Icc 1 (2^a)) ?_) ?_
    · intro p hp
      obtain ⟨hl,hp'⟩ := Nat.mem_primesLE.mp hp
      exact mem_Icc.mpr ⟨hp'.one_le,hl⟩
    rw [Nat.card_Icc]
    omega
  unfold slots
  omega

lemma assign {a : ℕ} (ha : 20 ≤ a) (S : Finset ℕ) (hs : S.card*a ≤ 2^a) :
    ∃ f : ℕ → ℕ, Set.InjOn f (↑S) ∧ ∀ p ∈ S, (f p).Prime ∧ 2^a < f p ∧ f p ≤ 2^(2*a) := by
  have h1 : Fintype.card (↑S : Type) ≤ (slots a).card := by
    rw [Fintype.card_coe]
    exact le_trans (Nat.le_mul_of_pos_right _ (by omega : 0 < a)) (hs.trans (enough ha))
  obtain ⟨g,hg⟩ := Function.Embedding.exists_of_card_le_finset h1
  let f := fun p => if h : p ∈ S then g ⟨p,h⟩ else 0
  refine ⟨f,?_,?_⟩
  · intro p hp q hq he
    change p ∈ S at hp
    change q ∈ S at hq
    simp only [f,dite_eq_left hp,dite_eq_left hq] at he
    exact congrArg Subtype.val (g.injective he)
  intro p hp
  have h : f p ∈ slots a := hg ⟨⟨p,hp⟩,by simp [f,hp]⟩
  simp only [slots,mem_sdiff,Nat.mem_primesLE] at h
  exact ⟨h.1.2,lt_of_not_ge (fun he => h.2 ⟨he,h.1.2⟩),h.1.1⟩

def span (k : ℕ) := 2^(3*k/4-1)
theorem congruences {a k u : ℕ} (ha : 20 ≤ a) (hk : 16*2^a ≤ k)
    (S : Finset ℕ) (h0 : 0 ∉ S) (hs : S.card*a ≤ 2^a) :
    ∃ z M : ℕ, 0 < M ∧ M ≤ 2^(k/4) ∧ ∀ j < span k,
      let n := z + M*j
      2^k ≤ n ∧ n < 2*2^k ∧ n ≡ 2*u [MOD primorial (2^a)] ∧
      ∀ p ∈ S, ∃ r : ℕ, r.Prime ∧ r ≤ 2^(2*a) ∧ n ≡ p [MOD r] := by
  obtain ⟨f,hf,hpr⟩ := assign ha S hs
  let Q := primorial (2^a)
  let t := insert 0 S
  let s := fun i : ℕ => if i = 0 then Q else f i
  let v := fun i : ℕ => if i = 0 then 2*u else i
  have hnz : ∀ i ∈ t, s i ≠ 0 := by
    intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · simpa [s,Q] using (primorial_pos (2^a)).ne'
    have hne : i ≠ 0 := fun h => h0 (h ▸ hi)
    simpa [s,hne] using (hpr i hi).1.ne_zero
  have hco : ∀ i ∈ S, (f i).Coprime Q := by
    intro i hi
    obtain ⟨hp,hg,_⟩ := hpr i hi
    exact hp.coprime_iff_not_dvd.mpr (fun hd => hg.not_ge (hp.dvd_primorial_iff.mp hd))
  have pp : Set.Pairwise (↑t) (fun i j => (s i).Coprime (s j)) := by
    intro i hi j hj hij
    by_cases hi0 : i=0
    · have hj0 : j ≠ 0 := by omega
      have hj' := (mem_insert.mp hj).resolve_left hj0
      simpa [s,hi0,hj0] using (hco j hj').symm
    have hi' := (mem_insert.mp hi).resolve_left hi0
    by_cases hj0 : j=0
    · simpa [s,hi0,hj0] using (hco i hi')
    have hj' := (mem_insert.mp hj).resolve_left hj0
    simp only [s,hi0,hj0,ite_false]
    exact (Nat.coprime_primes (hpr i hi').1 (hpr j hj').1).mpr (fun he => hij (hf hi' hj' he))
  let M := ∏ i ∈ t, s i
  have hM : M ≤ 2^(4*2^a) := by
    have h1 : (∏ i ∈ S, s i) ≤ (2^(2*a))^S.card := by
      rw [← prod_const]
      refine prod_le_prod ?_
      intro i hi
      have hne : i ≠ 0 := fun h => h0 (h ▸ hi)
      simpa [s,hne] using (hpr i hi).2.2
    unfold M t
    rw [prod_insert h0,show s 0 = Q by simp [s]]
    refine (Nat.mul_le_mul (primorial_le_four_pow _) h1).trans ?_
    rw [show (4:ℕ)=2^2 by decide,← pow_mul,← pow_mul,← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    nlinarith
  let b := Nat.chineseRemainderOfFinset v s t hnz pp
  have hb : (b:ℕ) < M := Nat.chineseRemainderOfFinset_lt_prod v s hnz pp
  let z := (b:ℕ) + M*(2^k/M+1)
  have hM0 : 0 < M := by omega
  have hq : M ≤ 2^(k/4) := hM.trans (Nat.pow_le_pow_right (by decide) (by omega))
  refine ⟨z,M,hM0,hq,?_⟩
  intro j hj
  let n := z + M*j
  have he : ∀ i ∈ t, n ≡ v i [MOD s i] := by
    intro i hi
    refine Nat.ModEq.trans ?_ (b.property i hi)
    apply Nat.ModEq.symm
    have heq : n = (b:ℕ) + M*(2^k/M+1+j) := by unfold n z; ring
    rw [heq]
    apply (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mpr
    rw [Nat.add_sub_cancel_left]
    exact dvd_mul_of_dvd_left (dvd_prod_of_mem s hi) _
  have hlow := Nat.lt_mul_div_succ (2^k) hM0
  have hu := Nat.mul_div_le (2^k) M
  have hspan : M*(j+2) ≤ 2^k := by
    have ha' := growth ha
    have hp : 1 ≤ 3*k/4 := by omega
    unfold span at hj
    have hj' : j+2 ≤ 2^(3*k/4) := by
      have ht : (2:ℕ)^(3*k/4) = 2^(3*k/4-1)*2 := by
        rw [← pow_succ, Nat.sub_add_cancel hp]
      omega
    refine (Nat.mul_le_mul hq hj').trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨by unfold z; omega,?_,?_,?_⟩
  · unfold z
    rw [mul_add,mul_one]
    rw [mul_add] at hspan
    omega

  · simpa [s,v,Q] using he 0 (mem_insert_self 0 S)
  intro p hp
  have hne : p ≠ 0 := fun h => h0 (h ▸ hp)
  exact ⟨f p,(hpr p hp).1,(hpr p hp).2.2,by
    simpa [s,v,hne] using he p (mem_insert_of_mem hp)⟩
#print axioms congruences

theorem prefix_block {a c k : ℕ} (ha : 400*2^c ≤ a) (hk : 16*2^a ≤ k) :
    ∃ z M : ℕ, 0 < M ∧ M ≤ 2^(k/4) ∧ ∀ j < span k,
      let n := z + M*j
      2^k ≤ n ∧ n < 2*2^k ∧ Even n ∧
      ∀ p : ℕ, p.Prime → p ≤ 2^(a+c) → ¬ (n-p).Prime := by
  have hc : c < (2:ℕ)^c := Nat.lt_pow_self (by decide)
  have ha20 : 20 ≤ a := by omega
  have hbig := growth ha20
  let H := 2^(a+c)
  have hH : 4*H ≤ (2:ℕ)^(2*a) := by
    rw [show 4*H = 2^(a+c+2) by unfold H; rw [pow_add 2 (a+c) 2]; omega]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hN : 4*(2:ℕ)^(2*a) ≤ 2^k := by
    rw [show (4:ℕ)=2^2 by decide,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨u,hu,hcount⟩ := good_shift ha
  have h0 : 0 ∉ remain H u := by
    intro h
    exact Nat.not_prime_zero (Nat.mem_primesLE.mp (mem_filter.mp h).1).2
  obtain ⟨z,M,hpos,hM,F⟩ := congruences (u:=u) ha20 hk (remain H u) h0 hcount
  refine ⟨z,M,hpos,hM,?_⟩
  intro j hj
  let n := z + M*j
  obtain ⟨hn,hn',hcng,hrem⟩ := F j hj
  change 2^k ≤ n at hn
  have hd2 : 2 ∣ primorial (2^a) := Nat.prime_two.dvd_primorial_iff.mpr (by omega)
  have h2 : n ≡ 2*u [MOD 2] := hcng.of_dvd hd2
  have hev : Even n := by
    rw [even_iff_two_dvd]
    exact Nat.modEq_zero_iff_dvd.mp (h2.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right 2 u)))
  refine ⟨hn,hn',hev,?_⟩
  intro p hp hpH hprime
  change p ≤ H at hpH
  obtain ⟨hul,huh⟩ := mem_Ico.mp hu
  change H ≤ u at hul
  change u < 2*H at huh
  have ht : 2^(2*a) < n-p := by omega
  have hex : ∃ r : ℕ, r.Prime ∧ r ≤ 2^(2*a) ∧ n ≡ p [MOD r] := by
    by_cases he : (2*u-p).Prime
    · exact hrem p (mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hpH,hp⟩,he⟩)
    let r := Nat.minFac (2*u-p)
    have hr : r.Prime := Nat.minFac_prime (by have := hp.two_le; omega)
    have hsq : r^2 ≤ (2^a)^2 := by
      rw [← pow_mul,mul_comm a 2]
      exact (Nat.minFac_sq_le_self (by have := hp.two_le; omega) he).trans (by omega)
    have hr' : r ≤ 2^a := by nlinarith
    have hd := hr.dvd_primorial_iff.mpr hr'
    have hpmod : p ≡ 2*u [MOD r] :=
      (Nat.modEq_iff_dvd' (by omega)).mpr (Nat.minFac_dvd _)
    exact ⟨r,hr,hr'.trans (Nat.pow_le_pow_right (by decide) (by omega)),(hcng.of_dvd hd).trans hpmod.symm⟩
  obtain ⟨r,hr,hr',hmod⟩ := hex
  have hd : r ∣ n-p := (Nat.modEq_iff_dvd' (by omega)).mp hmod.symm
  have h := hprime.eq_one_or_self_of_dvd r hd
  have := hr.two_le
  omega


def cutoff (k : ℕ) := k*(Nat.log 2 k-4)/25600

theorem long_progression (k : ℕ) (hk : 2^404 ≤ k) :
    ∃ z M : ℕ, 0 < M ∧ M ≤ 2^(k/4) ∧ ∀ j < span k,
      let n := z+M*j
      2^k ≤ n ∧ n < 2*2^k ∧ Even n ∧
      ∀ p : ℕ, p.Prime → p ≤ cutoff k → ¬ (n-p).Prime := by
  let a := Nat.log 2 k-4
  let c := Nat.log 2 (a/400)
  have hlog := Nat.le_log_of_pow_le (by decide : 1 < 2) hk
  have ha : 400 ≤ a := by unfold a; omega
  have hk0 : 0 < k := lt_of_lt_of_le (by positivity) hk
  have hl : 16*2^a ≤ k := by
    rw [show (16:ℕ)=2^4 by decide,← pow_add,show 4+a=Nat.log 2 k by unfold a; omega]
    exact Nat.pow_log_le_self _ hk0.ne'
  have hu : k < 32*2^a := by
    rw [show (32:ℕ)=2^5 by decide,← pow_add,show 5+a=Nat.log 2 k + 1 by unfold a; omega]
    exact Nat.lt_pow_succ_log_self (by decide) k
  have hc : 400*2^c ≤ a := by
    have h : 2^c ≤ a/400 := Nat.pow_log_le_self _ (by omega : a/400 ≠ 0)
    omega
  have hc' : a < 800*2^c := by
    have h : a/400 < 2^(c+1) := Nat.lt_pow_succ_log_self (by decide) (a/400)
    rw [pow_succ] at h
    omega
  have hcut : cutoff k ≤ 2^(a+c) := by
    have h : k*a ≤ 25600*2^(a+c) := by
      refine (Nat.mul_le_mul hu.le hc'.le).trans ?_
      rw [pow_add]
      exact le_of_eq (by ring)
    change k*a/25600 ≤ _
    omega
  obtain ⟨z,M,hpos,hM,F⟩ := prefix_block hc hl
  refine ⟨z,M,hpos,hM,?_⟩
  intro j hj
  obtain ⟨h1,h2,h3,h4⟩ := F j hj
  exact ⟨h1,h2,h3,fun p hp hu => h4 p hp (hu.trans hcut)⟩
#print axioms prefix_block
#print axioms long_progression

end GN53.Prefix

namespace GN53.Radial
open Finset
open scoped Classical
set_option maxHeartbeats 1500000

def divisors (n R : ℕ) := Nat.primesLE n.sqrt \ Nat.primesLE R

def Sifted (n R p : ℕ) : Prop :=
  ∀ r : ℕ, r.Prime → r ≤ R → ¬ p ≡ n [MOD r]

lemma distinct_factor {p q n r R lo : ℕ} (hr : r.Prime) (hR : 2 ≤ R) (hr' : R < r)
    (hp : p.Prime) (hq : q.Prime) (hp5 : 5 ≤ p) (hq5 : 5 ≤ q)
    (hp' : lo ≤ p ∧ p ≤ lo+2*R) (hq' : lo ≤ q ∧ q ≤ lo+2*R)
    (h1 : p ≡ n [MOD r]) (h2 : q ≡ n [MOD r]) (hle : p ≤ q) : p=q := by
  have he : p ≡ q [MOD 2] :=
    (hp.mod_two_eq_one_iff_ne_two.mpr (by omega)).trans
      (hq.mod_two_eq_one_iff_ne_two.mpr (by omega)).symm
  have hco := (Nat.coprime_primes Nat.prime_two hr).mpr (by omega)
  have hd : 2*r ∣ q-p := hco.mul_dvd_of_dvd_of_dvd
    ((Nat.modEq_iff_dvd' hle).mp he) ((Nat.modEq_iff_dvd' hle).mp (h1.trans h2.symm))
  by_contra hne
  have := Nat.le_of_dvd (by omega : 0 < q-p) hd
  omega

def Tests (k n x l u R lo : ℕ) (S : Finset ℕ) : Prop :=
  2 ≤ R ∧ ∀ p ∈ S, 5 ≤ p ∧ p < 2^k/2 ∧ p.Prime ∧ lo ≤ p ∧ p ≤ lo+2*R ∧
    l ≤ Nat.dist x p ∧ Nat.dist x p ≤ u ∧ Sifted n R p

/-- An empty window gives every sifted prime its own larger prime divisor. -/
lemma blockers {k n x l u R lo : ℕ} {S : Finset ℕ} (hn : 2^k ≤ n)
    (hs : Tests k n x l u R lo S) (he : ¬ Hit k n x l u) :
    S.card ≤ (divisors n R).card := by
  let f := fun p => (n-p).minFac
  have hf : ∀ p ∈ S, (f p).Prime ∧ R < f p ∧ f p ≤ n.sqrt ∧ p ≡ n [MOD f p] := by
    intro p hp
    obtain ⟨hp5,hpk,hpr,_,_,hl,hu,hsift⟩ := hs.2 p hp
    have hcomp : ¬(n-p).Prime :=
      fun h => he ⟨p,mem_filter.mpr ⟨mem_range.mpr hpk,hp5,hpr,h⟩,hl,hu⟩
    have hd : p ≡ n [MOD f p] := (Nat.modEq_iff_dvd' (by omega)).mpr (Nat.minFac_dvd _)
    have hr : (f p).Prime := Nat.minFac_prime (by omega)
    exact ⟨hr,lt_of_not_ge (fun h => hsift _ hr h hd),
      Nat.le_sqrt'.mpr ((Nat.minFac_sq_le_self (by omega) hcomp).trans (Nat.sub_le _ _)),hd⟩
  apply card_le_card_of_injOn f
  · intro p hp
    obtain ⟨h1,h2,h3,_⟩ := hf p hp
    exact mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨h3,h1⟩,fun h => h2.not_ge (Nat.mem_primesLE.mp h).1⟩
  intro p hp q hq heq
  obtain ⟨hp5,_,hpr,hpl,hpu,_⟩ := hs.2 p hp
  obtain ⟨hq5,_,hqr,hql,hqu,_⟩ := hs.2 q hq
  obtain ⟨hr,hR,_,h1⟩ := hf p hp
  have h2 := (hf q hq).2.2.2
  rw [← heq] at h2
  rcases le_total p q with h|h
  · exact distinct_factor (lo:=lo) hr hs.1 hR hpr hqr hp5 hq5 ⟨hpl,hpu⟩ ⟨hql,hqu⟩ h1 h2 h
  · exact (distinct_factor (lo:=lo) hr hs.1 hR hqr hpr hq5 hp5 ⟨hql,hqu⟩ ⟨hpl,hpu⟩ h2 h1 h).symm

def Cert (k n x l u : ℕ) : Prop :=
  ∃ R lo S, Tests k n x l u R lo S ∧ (divisors n R).card < S.card

noncomputable def certified (k n x : ℕ) (L U : ℕ → ℕ) (m : ℕ) :=
  (range m).filter fun i => Cert k n x (L i) (U i)

lemma cert_path {k n x m t : ℕ} {L U : ℕ → ℕ} (hn : 2^k ≤ n) (hl : Ladder k L U m)
    (hc : t ≤ (certified k n x L U m).card) : Path k n x t (L m) := by
  apply choose hl
  refine hc.trans (card_le_card ?_)
  intro i hi
  obtain ⟨him,R,lo,S,hs,hc⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨him,Classical.byContradiction fun h => hc.not_ge (blockers hn hs h)⟩
end GN53.Radial
#print axioms GN53.Radial.blockers
#print axioms GN53.Radial.cert_path

namespace GN53.Radial
open Finset
open scoped Classical
set_option maxHeartbeats 1200000

def Evidence (k n : ℕ) : Prop :=
  threshold k < (pairs k n).card ∨
  (¬ ∃ C ⊆ radii k n 0 n, Covers (radii k n 0 n) C ∧ C.card < k/3) ∨
  (∃ x ∈ pairs k n, ∃ b, k ≤ b ∧ Away n x (k/3) b ∧
    ¬ ∃ C ⊆ radii k n x b, Covers (radii k n x b) C ∧ C.card < k/3-1) ∨
  ∃ (L U : ℕ → ℕ) (m : ℕ), Ladder k L U m ∧
    ((L m ≤ n ∧ k/3 ≤ (certified k n 0 L U m).card) ∨
      ∃ x ∈ pairs k n, Away n x (k/3) (L m) ∧ k/3-1 ≤ (certified k n x L U m).card)

theorem evidence_target {k n : ℕ} (hk : 20 ≤ k) (hn : 2^k ≤ n)
    (h : Evidence k n) : target k n := by
  by_contra hf
  obtain ⟨hz,hp⟩ := concentrated hk hn hf
  rcases h with ht|h0|⟨x,hx,b,hb,ha,hnc⟩|⟨L,U,m,hl,h⟩
  · exact hf (from_count hk hn ht)
  · exact h0 hz
  · exact hnc (hp _ hx b hb ha)
  rcases h with ⟨hb,hc⟩|⟨x,hx,ha,hc⟩
  · exact hf (zero hn hb (cert_path hn hl hc))
  have ht : k/3-1+1=k/3 := by omega
  exact hf (pivot hn ht hx (by rw [ht]; exact ha) (cert_path hn hl hc))

theorem radial_reduction (h : ∀ k ≥ 20, ∀ n, 2^k ≤ n → n < 2*2^k → Even n → Evidence k n) :
    (by
  classical
  exact
    ∀ k : ℕ, 20 ≤ k →
      let N : ℕ := 2 ^ k
      ∀ n : ℕ, N ≤ n → n < 2*N → Even n →
        let d := k/3
        ∃ p : ℕ → ℕ, (∀ i < d, 5 ≤ p i ∧ p i < N/2 ∧ Nat.Prime (p i) ∧ Nat.Prime (n-p i)) ∧
          let C := fun f : ℕ → ℕ => (∑ i ∈ Finset.range d,
            if f i = 0 then 0 else if f i = 1 then p i else n-p i) % n
          ∀ f g : ℕ → ℕ, (∀ i < d, f i < 3 ∧ g i < 3) → (∃ i < d, f i ≠ g i) →
            k ≤ Nat.dist (C f) (C g) ∧ Nat.dist (C f) (C g) + k ≤ n) := by
  intro k hk N n hn hu he
  exact evidence_target hk hn (h k hk n hn hu he)

theorem simultaneous_holes (k : ℕ) (hk : 2^404 ≤ k) :
    ∃ z M : ℕ, 0 < M ∧ M ≤ 2^(k/4) ∧ ∀ j < Prefix.span k,
      let n := z+M*j
      2^k ≤ n ∧ n < 2*2^k ∧ Even n ∧
      (∀ p ∈ pairs k n, Prefix.cutoff k < p) ∧
      (∀ m i, i < m → top k i ≤ Prefix.cutoff k → i ∈ missing k n 0 (base k) (top k) m) := by
  obtain ⟨z,M,hpos,hM,F⟩ := Prefix.long_progression k hk
  refine ⟨z,M,hpos,hM,?_⟩
  intro j hj
  let n := z+M*j
  obtain ⟨hn,hu,he,hp⟩ := F j hj
  have hcut : ∀ p ∈ pairs k n, Prefix.cutoff k < p := by
    intro p h
    obtain ⟨_,_,h1,h2⟩ := mem_filter.mp h
    exact lt_of_not_ge (fun h3 => hp p h1 h3 h2)
  refine ⟨hn,hu,he,hcut,?_⟩
  intro m i hi ht
  refine mem_filter.mpr ⟨mem_range.mpr hi,?_⟩
  rintro ⟨p,hp',_,hhi⟩
  rw [Nat.dist_eq_sub_of_le (Nat.zero_le _),Nat.sub_zero] at hhi
  exact (hcut p hp').not_ge (hhi.trans ht)

def start (k : ℕ) := 2^(k/15)

lemma high_ladder {k : ℕ} (hk : 120 ≤ k) :
    k ≤ start k ∧ Prefix.cutoff k < start k ∧ base (start k) (6*(k/15)) ≤ 2^k := by
  let a := k/15
  have ha : 8 ≤ a := by unfold a; omega
  have hg : ∀ j : ℕ, 8 ≤ j → 15*(j+1) ≤ 2^j := by
    intro j hj
    induction j,hj using Nat.le_induction with
    | base => decide
    | succ j hj ih => rw [pow_succ 2 j]; omega
  have h1 : k ≤ 2^a := le_trans (by unfold a; omega) (hg a ha)
  refine ⟨h1,?_,?_⟩
  · have hk' : k ≤ 30*a := by unfold a; omega
    have hlog : Nat.log 2 k-4 ≤ 30*a := by have := Nat.log_le_self 2 k; omega
    have h : k*(Nat.log 2 k-4) ≤ 900*2^a := by
      refine (Nat.mul_le_mul hk' hlog).trans ?_
      rw [show 30*a*(30*a) = 900*a^2 by ring]
      exact Nat.mul_le_mul_left _ (Prefix.square_growth ha)
    have hpos : 0 < (2:ℕ)^a := by positivity
    change k*(Nat.log 2 k-4)/25600 < 2^a
    omega
  · have hp : 5^(6*a) ≤ (2:ℕ)^(14*a) := by
      rw [pow_mul,pow_mul]
      exact Nat.pow_le_pow_left (by decide) _
    refine (Nat.mul_le_mul_left (2^a) hp).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold a; omega)

theorem high_forced {k n : ℕ} (hk : 120 ≤ k) (hn : 2^k ≤ n) (hf : ¬target k n) :
    6*(k/15)+1-k/3 ≤ (missing k n 0 (base (start k)) (top (start k)) (6*(k/15))).card ∧
      ∀ i : ℕ, Prefix.cutoff k < base (start k) i := by
  obtain ⟨hs,hc,hb⟩ := high_ladder hk
  have := forced hn (five hs _) (hb.trans hn) hf
  exact ⟨by omega,fun i => hc.trans_le (Nat.le_mul_of_pos_right _ (by positivity))⟩

theorem high_reduction
    (small : ∀ k ≥ 20, k < 120 → ∀ n, 2^k ≤ n → n < 2*2^k → Even n → target k n)
    (large : ∀ k ≥ 120, ∀ n, 2^k ≤ n → n < 2*2^k → Even n →
      Evidence k n ∨ (missing k n 0 (base (start k)) (top (start k)) (6*(k/15))).card ≤
        6*(k/15)-k/3) : (by
  classical
  exact
    ∀ k : ℕ, 20 ≤ k →
      let N : ℕ := 2 ^ k
      ∀ n : ℕ, N ≤ n → n < 2*N → Even n →
        let d := k/3
        ∃ p : ℕ → ℕ, (∀ i < d, 5 ≤ p i ∧ p i < N/2 ∧ Nat.Prime (p i) ∧ Nat.Prime (n-p i)) ∧
          let C := fun f : ℕ → ℕ => (∑ i ∈ Finset.range d,
            if f i = 0 then 0 else if f i = 1 then p i else n-p i) % n
          ∀ f g : ℕ → ℕ, (∀ i < d, f i < 3 ∧ g i < 3) → (∃ i < d, f i ≠ g i) →
            k ≤ Nat.dist (C f) (C g) ∧ Nat.dist (C f) (C g) + k ≤ n) := by
  intro k hk N n hn hu he
  by_cases h : k < 120
  · exact small k hk h n hn hu he
  have hk' : 120 ≤ k := by omega
  rcases large k hk' n hn hu he with h|h
  · exact evidence_target hk hn h
  by_contra hf
  have := (high_forced hk' hn hf).1
  omega

end GN53.Radial
#print axioms GN53.Radial.high_forced
#print axioms GN53.Radial.high_reduction
#print axioms GN53.Radial.evidence_target
#print axioms GN53.Radial.radial_reduction
#print axioms GN53.Radial.simultaneous_holes
