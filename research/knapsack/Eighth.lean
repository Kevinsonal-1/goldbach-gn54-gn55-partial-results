import Cross8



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



open Filter
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open scoped Classical
set_option maxHeartbeats 1400000

def board (k : ℕ) := (Ico (2^k) (2*2^k)).filter Even
noncomputable def bad (k : ℕ) := (board k).filter fun n => ¬ target k n
def zone (k n : ℕ) := BulkCircle.good (2*2^k) n

lemma legal_zone {k n p : ℕ} (hk : 20 ≤ k) (hp : p ∈ zone k n) : p ∈ pairs k n := by
  have hx : 2^20 ≤ 2^k := Nat.pow_le_pow_right (by decide) hk
  obtain ⟨_,h1,h2,h3⟩ := Finset.mem_filter.mp hp
  unfold BulkCircle.left at h1 h2
  unfold BulkCircle.length at h2
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by omega,h3⟩

lemma margin {k : ℕ} (hk : 720 ≤ k) :
    576*(threshold k*(k+1)^2) ≤ BulkCircle.length (2*2^k) := by
  let a := k/18
  have ha : 20 ≤ a := by unfold a; omega
  have hu : k < 18*(a+1) := by unfold a; omega
  have h1 : k+1 ≤ 2^a := by have := growth ha; omega
  have h2 := Nat.mul_le_mul (threshold_bound (by omega : 20 ≤ a+1) hu.le) (Nat.pow_le_pow_left h1 2)
  have h3 : 2^15*(threshold k*(k+1)^2) ≤ 2^k := by
    refine le_trans (Nat.mul_le_mul_left (2^15) h2) ?_
    rw [← pow_mul,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold a; omega)
  unfold BulkCircle.length
  omega

lemma thin {k n : ℕ} (hk : 720 ≤ k) (hn : n ∈ board k)
    (hs : (zone k n).card ≤ threshold k) : n ∈ BulkCircle.holes (2*2^k) := by
  have h0 : 2*(2:ℕ)^k/2 = 2^k := by omega
  have he : n ∈ BulkCircle.target (2*2^k) := by
    unfold BulkCircle.target
    rw [h0]
    exact hn
  have hlog : Real.log ((2*2^k:ℕ):ℝ) ≤ (k:ℝ)+1 := by
    rw [← pow_succ',Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Nat.cast_add,Nat.cast_one]
    nlinarith [Real.log_two_lt_d9,Nat.cast_nonneg (α:=ℝ) k]
  have hpos : 0 ≤ Real.log ((2*2^k:ℕ):ℝ) := Real.log_nonneg
    (by exact_mod_cast (show 0 < 2*2^k by positivity))
  refine mem_filter.mpr ⟨he,?_⟩
  calc
    _ ≤ (threshold k:ℝ)*((k:ℝ)+1)^2 :=
      mul_le_mul (Nat.cast_le.mpr hs) (pow_le_pow_left₀ hpos hlog _) (sq_nonneg _) (by positivity)
    _ ≤ _ := by
      apply (le_div_iff₀ (by norm_num : (0:ℝ)<576)).mpr
      rw [mul_comm]
      exact_mod_cast margin hk

def sparse (k : ℕ) := (board k).filter fun n => (zone k n).card ≤ threshold k

theorem bad_subset (k : ℕ) (hk : 20 ≤ k) : bad k ⊆ sparse k := by
  intro n hn
  obtain ⟨hb,hf⟩ := mem_filter.mp hn
  refine mem_filter.mpr ⟨hb,?_⟩
  by_contra! h
  have hlo := (mem_Ico.mp (mem_filter.mp hb).1).1
  exact hf (from_count hk hlo (h.trans_le (card_le_card (fun _ h => legal_zone hk h))))

#print axioms thin
#print axioms bad_subset


theorem sparse_polylog (e : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ, 720 ≤ K ∧ ∀ k ≥ K,
      ((sparse k).card:ℝ) * ((k:ℝ)+1)^e ≤ C * (2:ℝ)^k := by
  obtain ⟨C,hC,hbound⟩ := BulkCircle.band_bound e
  obtain ⟨X,hX⟩ := eventually_atTop.mp hbound
  refine ⟨2^e*C*2,by positivity,max 720 X,le_max_left _ _,?_⟩
  intro k hk
  have hk' : 720 ≤ k := by omega
  have hu : X ≤ 2*2^k :=
    le_trans ((by omega : X ≤ k).trans (Nat.lt_two_pow_self).le) (by omega)
  have hs : sparse k ⊆ BulkCircle.holes (2*2^k) := by
    intro n hn
    exact thin hk' (mem_filter.mp hn).1 (mem_filter.mp hn).2
  have hl : (k:ℝ)+1 ≤ 2*Real.log ((2*2^k:ℕ):ℝ) := by
    rw [← pow_succ',Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Nat.cast_add,Nat.cast_one]
    nlinarith [Real.log_two_gt_d9,Nat.cast_nonneg (α:=ℝ) k]
  calc
    _ ≤ ((BulkCircle.holes (2*2^k)).card:ℝ) * (2*Real.log ((2*2^k:ℕ):ℝ))^e :=
      mul_le_mul (Nat.cast_le.mpr (card_le_card hs)) (pow_le_pow_left₀ (by positivity) hl _)
        (by positivity) (by positivity)
    _ = (2:ℝ)^e * (((BulkCircle.holes (2*2^k)).card:ℝ) *
        (Real.log ((2*2^k:ℕ):ℝ))^e) := by rw [mul_pow]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (hX _ hu) (by positivity :
      (0:ℝ) ≤ 2^e)).trans_eq (by push_cast; ring)

theorem exceptions (e : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ, 720 ≤ K ∧ ∀ k ≥ K,
      ((bad k).card:ℝ) ≤ C * (2:ℝ)^k / ((k:ℝ)+1)^e := by
  obtain ⟨C,hC,K,hK,hs⟩ := sparse_polylog e
  refine ⟨C,hC,K,hK,?_⟩
  intro k hk
  apply (le_div_iff₀ (by positivity : 0 < ((k:ℝ)+1)^e)).mpr
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card
    (bad_subset k (by omega)))) (by positivity : (0:ℝ) ≤ ((k:ℝ)+1)^e)).trans (hs k hk)
#print axioms sparse_polylog
#print axioms exceptions


end GN53
