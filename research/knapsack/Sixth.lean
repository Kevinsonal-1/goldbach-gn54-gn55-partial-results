import Mathlib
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


end GN53

namespace GN53
open Finset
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


end GN53.Radial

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


end GN53.Radial

namespace GN53
open Finset
def cost (k d : ℕ) := (k+1)*((2*d)*((4*d+5)*((8*d+2*k+1)*k)))

def threshold (k : ℕ) := cost k (k/3) * 3^(k/3-2)



end GN53

namespace GN53
open Finset
lemma growth {a : ℕ} (ha : 20 ≤ a) : 256*a ≤ 2^a := by
  induction a, ha using Nat.le_induction with
  | base => decide
  | succ a ha ih => rw [pow_succ]; omega

def smallPrimes (a : ℕ) := (2^(17*a) : ℕ).primesLE \ range 5
end GN53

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

end GN53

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


end GN53.Radial

namespace GN53.Packets
open Finset Radial
open scoped Classical
set_option maxHeartbeats 1400000

def Level (r : ℤ) (j : ℕ) : Prop := (3:ℤ)^j ∣ r ∧ ¬ (3:ℤ)^(j+1) ∣ r

lemma cancel3 {r c : ℤ} {j : ℕ} (hr : Level r j) (hc : |c| ≤ 2)
    (hd : (3:ℤ)^(j+1) ∣ c*r) : c=0 := by
  obtain ⟨⟨v,hv⟩,he⟩ := hr
  have h3 : ¬ (3:ℤ) ∣ v := by
    intro h
    rw [hv,pow_succ] at he
    exact he (mul_dvd_mul_left _ h)
  rw [hv,mul_left_comm,pow_succ] at hd
  have h := (mul_dvd_mul_iff_left (by positivity : (3:ℤ)^j ≠ 0)).mp hd
  have h1 := ((show Prime (3:ℤ) by norm_num).dvd_or_dvd h).resolve_right h3
  rw [abs_le] at hc
  omega

theorem first_level {t : ℕ} {r c : ℕ → ℤ} (hr : ∀ i < t, Level (r i) i)
    (hc : ∀ i < t, |c i| ≤ 2) (he : ∃ i < t, c i ≠ 0) :
    (∑ i ∈ range t, c i*r i) ≠ 0 := by
  let j := Nat.find he
  obtain ⟨hj,hne⟩ : j < t ∧ c j ≠ 0 := Nat.find_spec he
  intro hz
  have h : (3:ℤ)^(j+1) ∣ ∑ i ∈ (range t).erase j, c i*r i := by
    refine dvd_sum ?_
    intro i hi
    obtain ⟨hne',hi'⟩ := mem_erase.mp hi
    have hit := mem_range.mp hi'
    by_cases hlt : i < j
    · have h0 : c i = 0 := by
        by_contra hi0
        exact Nat.find_min he hlt ⟨hit,hi0⟩
      rw [h0,zero_mul]
      exact dvd_zero _
    exact dvd_mul_of_dvd_right ((pow_dvd_pow 3 (by omega : j+1 ≤ i)).trans (hr i hit).1) _
  rw [← add_sum_erase _ _ (mem_range.mpr hj)] at hz
  apply hne
  apply cancel3 (hr j hj) (hc j hj)
  rw [show c j*r j = -(∑ i ∈ (range t).erase j, c i*r i) by omega]
  exact dvd_neg.mpr h

/-- The labels have distinct ternary valuations. A common rational step is allowed. -/
def Local (k n x t b u D Q E : ℕ) : Prop :=
  0 < D ∧ D*b+2*t*E ≤ Q ∧
    ∀ i < t, ∃ y ∈ pairs k n, Nat.dist x y ≤ u ∧
      ∃ r : ℤ, Level r i ∧ |(D:ℤ)*shift x y - Q*r| ≤ E

def Chunk (k n x t b B : ℕ) : Prop :=
  ∃ p : ℕ → ℕ, (∀ i < t, p i ∈ pairs k n) ∧ b + 2*(∑ i ∈ range t, Nat.dist x (p i)) ≤ B ∧
  ∀ c : ℕ → ℤ, (∀ i < t, |c i| ≤ 2) → (∃ i < t, c i ≠ 0) →
    (b:ℤ) ≤ |∑ i ∈ range t, c i * shift x (p i)|

theorem from_local {k n x t b B u D Q E : ℕ} (h : Local k n x t b u D Q E)
    (hcap : b+2*t*u ≤ B) : Chunk k n x t b B := by
  obtain ⟨hD,hslack,h⟩ := h
  have H : ∀ i < t, ∃ y : ℕ, ∃ r : ℤ, y ∈ pairs k n ∧ Nat.dist x y ≤ u ∧
        Level r i ∧ |(D:ℤ)*shift x y-Q*r| ≤ E := by
    intro i hi
    obtain ⟨y,hy,hu,r,hr,he⟩ := h i hi
    exact ⟨y,r,hy,hu,hr,he⟩
  choose! p r hp hu hr herr using H
  refine ⟨p,hp,?_,?_⟩
  · have ht : (∑ i ∈ range t, Nat.dist x (p i)) ≤ t*u := by
      refine (sum_le_sum (g:=fun _ => u) (fun i hi => hu i (mem_range.mp hi))).trans ?_
      simp
    rw [mul_assoc] at hcap
    omega
  intro c hc hne
  have hnz := first_level hr hc hne
  have hbig : (Q:ℤ) ≤ |(Q:ℤ)*(∑ i ∈ range t, c i*r i)| := by
    rw [abs_mul,Nat.abs_cast]
    exact le_mul_of_one_le_right (by positivity) (by rw [abs_eq_max_neg]; omega)
  have he : |(D:ℤ)*(∑ i ∈ range t, c i*shift x (p i)) -
      (Q:ℤ)*(∑ i ∈ range t, c i*r i)| ≤ 2*(t:ℤ)*E := by
    rw [mul_sum,mul_sum,← sum_sub_distrib]
    refine le_trans (abs_sum_le_sum_abs _ _) ?_
    refine le_trans (sum_le_sum (g:=fun _ => 2*(E:ℤ)) ?_) (by simp; exact le_of_eq (by ring))
    intro i hi
    rw [mul_left_comm (D:ℤ),mul_left_comm (Q:ℤ),← mul_sub,abs_mul]
    exact mul_le_mul (hc i (mem_range.mp hi)) (herr i (mem_range.mp hi))
      (abs_nonneg _) (by decide)
  have hs : (D:ℤ)*b+2*(t:ℤ)*E ≤ Q := by exact_mod_cast hslack
  apply le_of_mul_le_mul_left _ (show (0:ℤ) < D by omega)
  rw [← Nat.abs_cast D,← abs_mul,Nat.abs_cast]
  simp only [abs_eq_max_neg] at he hbig ⊢
  omega

#print axioms first_level
#print axioms from_local

theorem append {k n x t b l B : ℕ} (h1 : Path k n x t b) (h2 : Chunk k n x l b B) :
    Path k n x (t+l) B := by
  obtain ⟨p,hp⟩ := h1
  obtain ⟨y,hy,hcost,hsep⟩ := h2
  let q := fun i => if i<t then p i else y (i-t)
  have he : ∀ i < t, q i = p i := fun i hi => by simp [q,hi]
  have he' : ∀ i, q (t+i) = y i := fun i => by simp [q]
  refine ⟨q,?_,?_,?_⟩
  · intro i hi
    by_cases ht : i < t
    · rw [he i ht]
      exact hp.1 i ht
    · simp only [q,ht,ite_false]
      exact hy _ (by omega)
  · rw [sum_range_add]
    simp only [he']
    rw [show (∑ i ∈ range t, Nat.dist x (q i)) = ∑ i ∈ range t, Nat.dist x (p i) from
      sum_congr rfl (fun i hi => by rw [he i (mem_range.mp hi)])]
    have := hp.2.1
    omega
  intro c hc hne
  rw [sum_range_add]
  simp only [he']
  rw [show (∑ i ∈ range t, c i*shift x (q i)) = ∑ i ∈ range t, c i*shift x (p i) from
    sum_congr rfl (fun i hi => by rw [he i (mem_range.mp hi)])]
  have hc' : ∀ i < t, |c i| ≤ 2 := fun i hi => hc i (by omega)
  by_cases h : ∃ i < l, c (t+i) ≠ 0
  · have hy' := hsep (fun i => c (t+i)) (fun i hi => hc _ (by omega)) h
    have hp' := bound hp hc'
    simp only [abs_eq_max_neg] at hy' hp' ⊢
    omega
  push Not at h
  rw [sum_eq_zero (s:=range l) (f:=fun i => c (t+i)*shift x (y i))
    (fun i hi => by rw [h i (mem_range.mp hi),zero_mul]),add_zero]
  apply hp.2.2 c hc'
  obtain ⟨j,hj,hj'⟩ := hne
  refine ⟨j,?_,hj'⟩
  by_contra! hge
  exact hj' (by simpa only [Nat.add_sub_of_le hge] using h (j-t) (by omega))

lemma trim {k n x t l b : ℕ} (h : Path k n x t b) (hl : l ≤ t) : Path k n x l b := by
  obtain ⟨p,hp,hb,hsep⟩ := h
  have hsub := range_mono hl
  refine ⟨p,fun i hi => hp i (by omega),?_,?_⟩
  · exact le_trans (Nat.add_le_add_right
      (Nat.mul_le_mul_left 2 (sum_le_sum_of_subset hsub)) _) hb
  intro c hc hne
  let f := fun i => if i<l then c i else 0
  have hf : ∀ i<t, |f i| ≤ 2 := by
    intro i _
    unfold f
    split
    · exact hc i (by assumption)
    · norm_num
  have he : ∃ i<t, f i ≠ 0 := by
    obtain ⟨i,hi,h1⟩ := hne
    exact ⟨i,by omega,by simpa [f,hi] using h1⟩
  have h' := hsep f hf he
  rw [← sum_subset hsub (f:=fun i => f i*shift x (p i))
    (fun i _ hi => by simp [f,mem_range.mpr.mt hi])] at h'
  rwa [sum_congr (s₁:=range l) (f:=fun i => f i*shift x (p i)) (g:=fun i => c i*shift x (p i))
    rfl (fun i hi => by simp [f,mem_range.mp hi])] at h'

lemma plain {k n x t l b : ℕ} (h : Path k n x t b) :
    Path k n x (t+(occupied k n x (base b) (top b) l).card) (base b l) := by
  induction l with
  | zero => rw [show occupied k n x (base b) (top b) 0 = ∅ by ext; simp [occupied]]; simpa [base] using h
  | succ l ih =>
    have hb := (five (le_refl b) (l+1)).2 l (by omega)
    by_cases hh : Hit k n x (base b l) (top b l)
    · have hnot : l ∉ occupied k n x (base b) (top b) l := by simp [occupied]
      have he : occupied k n x (base b) (top b) (l+1) =
          insert l (occupied k n x (base b) (top b) l) := by
        simp only [occupied,range_add_one,filter_insert,hh,ite_true]
      rw [he,card_insert_of_notMem hnot,← add_assoc]
      obtain ⟨y,hy,hlo,hhi⟩ := hh
      exact Radial.extend ih hy hlo (by omega)
    · have he : occupied k n x (base b) (top b) (l+1) =
          occupied k n x (base b) (top b) l := by
        simp only [occupied,range_add_one,filter_insert,hh,ite_false]
      rw [he]
      exact widen ih (by omega)

#print axioms append
#print axioms trim
#print axioms plain

def Seven (k n x b : ℕ) : Prop :=
  ∀ i < 7, ∃ y ∈ pairs k n, 625*b ≤ Nat.dist x y ∧ Nat.dist x y ≤ 1116*b ∧
    ∃ r : ℤ, Level r i ∧ |50*shift x y - 65*(b:ℤ)*r| ≤ b

theorem seven_chunk {k n x b : ℕ} (h : Seven k n x b) :
    Chunk k n x 7 b (base b 6) := by
  apply from_local (u:=1116*b) (D:=50) (Q:=65*b) (E:=b)
  · refine ⟨by decide,by omega,?_⟩
    intro i hi
    obtain ⟨p,hp,_,hu,r,hr,he⟩ := h i hi
    exact ⟨p,hp,hu,r,hr,by push_cast; exact he⟩
  · unfold base; omega

noncomputable def Ordinary (k n x b l : ℕ) := (occupied k n x (base b) (top b) l).card

lemma base_add (s a l : ℕ) : base s (a+l) = base (base s a) l := by
  unfold base
  rw [pow_add,mul_assoc]

lemma ordinary_split (k n x b a l : ℕ) : Ordinary k n x b (a+l) =
    Ordinary k n x b a + Ordinary k n x (base b a) l := by
  unfold Ordinary occupied
  simp only [card_filter]
  rw [sum_range_add]
  congr 1
  apply sum_congr rfl
  intro i _
  unfold top
  rw [base_add]

noncomputable def credit (k n x b : ℕ) := if Seven k n x b then 7 else Ordinary k n x b 6

lemma basic_bound (k n x b l : ℕ) : Ordinary k n x b l ≤ l := by
  exact le_trans (card_le_card (filter_subset _ _)) (card_range _).le

theorem credit_path {k n x t b : ℕ} (h : Path k n x t b) :
    Path k n x (t+credit k n x b) (base b 6) := by
  unfold credit
  split
  · exact append h (seven_chunk (by assumption))
  · exact plain h

noncomputable def score (k n x s g : ℕ) :=
  ∑ i ∈ range g, credit k n x (base s (6*i))

theorem scored {k n x s g : ℕ} (hs : k ≤ s) :
    Path k n x (score k n x s g) (base s (6*g)) := by
  induction g with
  | zero =>
    rw [show score k n x s 0 = 0 by simp [score]]
    exact ⟨fun _ => 0,by simp,by simpa [base] using hs,by simp⟩
  | succ g ih =>
    unfold score
    rw [sum_range_succ,mul_add,mul_one,base_add]
    exact credit_path ih

noncomputable def extra (k n x b : ℕ) :=
  if Seven k n x b then 7 - Ordinary k n x b 6 else 0

theorem exact_gain (k n x s g : ℕ) :
    score k n x s g = Ordinary k n x s (6*g) +
      ∑ i ∈ range g, extra k n x (base s (6*i)) := by
  induction g with
  | zero =>
    have h := basic_bound k n x s 0
    simp [score,show Ordinary k n x s 0 = 0 by omega]
  | succ g ih =>
    have he : score k n x s (g+1) = score k n x s g + credit k n x (base s (6*g)) := by
      unfold score
      rw [sum_range_succ]
    rw [he,ih,sum_range_succ,mul_add,mul_one,ordinary_split]
    have := basic_bound k n x (base s (6*g)) 6
    unfold credit extra
    split <;> omega

theorem at_zero {k n s g : ℕ} (hn : 2^k ≤ n) (hs : k ≤ s) (hb : base s (6*g) ≤ n)
    (hc : k/3 ≤ score k n 0 s g) : target k n :=
  zero hn hb (trim (scored hs) hc)

theorem at_pivot {k n x s g : ℕ} (hk : 20 ≤ k) (hn : 2^k ≤ n) (hs : k ≤ s)
    (hx : x ∈ pairs k n) (ha : Away n x (k/3) (base s (6*g)))
    (hc : k/3-1 ≤ score k n x s g) : target k n := by
  have ht : k/3-1+1=k/3 := by omega
  exact pivot hn ht hx (by rw [ht]; exact ha) (trim (scored hs) hc)
#print axioms seven_chunk
#print axioms exact_gain
#print axioms at_zero
#print axioms at_pivot

def band (k n x L W : ℕ) :=
  (pairs k n).filter (fun y => x+L ≤ y ∧ y < x+L+W)

def Sourced (k n x t b B L W : ℕ) : Prop :=
  ∃ p : ℕ → ℕ, (∀ i < t, p i ∈ band k n x L W) ∧ b + 2*(∑ i ∈ range t, Nat.dist x (p i)) ≤ B ∧
  ∀ c : ℕ → ℤ, (∀ i < t, |c i| ≤ 2) → (∃ i < t, c i ≠ 0) →
    (b:ℤ) ≤ |∑ i ∈ range t, c i * shift x (p i)|

theorem sourced {k n x t b B L W : ℕ} (hb : 0 < b) (ht : 2 ≤ t)
    (hL : 2*t*W + b ≤ L) (hB : b + 2*t*(L+W) ≤ B)
    (hc : b * 3^(t-2) < (band k n x L W).card) : Sourced k n x t b B L W := by
  have hmap : ∀ p ∈ band k n x L W, p%b ∈ range b :=
    fun _ _ => mem_range.mpr (Nat.mod_lt _ hb)
  obtain ⟨v,_,hv⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to (n:=3^(t-2)) hmap
    (by rw [card_range]; exact hc)
  obtain ⟨p,hp,ha⟩ := tree (t-2) _ hv
  rw [Nat.sub_add_cancel ht] at hp ha
  have hp' : ∀ i<t, p i ∈ pairs k n ∧ (x+L ≤ p i ∧ p i < x+L+W) ∧ p i % b = v := by
    intro i hi
    obtain ⟨h1,h2⟩ := mem_filter.mp (hp _ hi)
    exact ⟨(mem_filter.mp h1).1,(mem_filter.mp h1).2,h2⟩
  refine ⟨p,fun i hi => (mem_filter.mp (hp i hi)).1,?_,?_⟩
  · have hh : (∑ i ∈ range t, Nat.dist x (p i)) ≤ t*(L+W) := by
      refine (sum_le_sum (g:=fun _ => L+W) ?_).trans (by simp)
      intro i hi
      have := (hp' i (mem_range.mp hi)).2.1
      rw [Nat.dist_eq_sub_of_le (by omega : x ≤ p i)]
      omega
    rw [mul_assoc] at hB
    omega
  intro c hc he
  let C := ∑ i ∈ range t, c i
  by_cases hz : C = 0
  · have h0 : (∑ i ∈ range t, c i * shift x (p i)) =
        ∑ i ∈ range t, c i * (p i:ℤ) := by
      unfold shift
      simp only [mul_sub,sum_sub_distrib,← sum_mul]
      unfold C at hz
      rw [hz,zero_mul,sub_zero]
    rw [h0]
    have hne : (∑ i ∈ range t, c i*(p i:ℤ)) ≠ 0 := by
      intro h
      obtain ⟨i,hi,hc'⟩ := he
      exact hc' (ha c hc hz h i hi)
    have hd : (b:ℤ) ∣ ∑ i ∈ range t, c i*(p i:ℤ) := by
      have h : (∑ i ∈ range t, c i*(p i:ℤ)) ≡ C*p 0 [ZMOD (b:ℤ)] := by
        unfold C
        rw [sum_mul]
        refine Int.ModEq.sum fun i hi => Int.ModEq.mul_left _ ?_
        exact Int.natCast_modEq_iff.mpr
          ((hp' i (mem_range.mp hi)).2.2.trans (hp' 0 (by omega)).2.2.symm)
      rw [hz,zero_mul,Int.modEq_zero_iff_dvd] at h
      exact h
    exact Int.le_of_dvd (abs_pos.mpr hne) (by
      rcases le_total 0 (∑ i ∈ range t, c i*(p i:ℤ)) with h|h
      · rwa [abs_of_nonneg h]
      · rwa [abs_of_nonpos h,dvd_neg])
  have hbig : (L:ℤ) ≤ |C*L| := by
    rw [abs_mul,Nat.abs_cast]
    exact le_mul_of_one_le_left (by positivity) (by rw [abs_eq_max_neg]; omega)
  have hsmall : |(∑ i ∈ range t, c i*shift x (p i)) - C*L| ≤ 2*(t:ℤ)*W := by
    unfold C
    rw [sum_mul,← sum_sub_distrib]
    refine le_trans (abs_sum_le_sum_abs _ _) ?_
    refine le_trans (sum_le_sum (g:=fun _ => 2*(W:ℤ)) ?_) (by simp; exact le_of_eq (by ring))
    intro i hi
    have := (hp' i (mem_range.mp hi)).2.1
    rw [← mul_sub,abs_mul]
    apply mul_le_mul (hc i (mem_range.mp hi)) _ (abs_nonneg _) (by decide)
    unfold shift
    rw [abs_eq_max_neg]
    omega
  have hl : 2*(t:ℤ)*W+b ≤ L := by exact_mod_cast hL
  simp only [abs_eq_max_neg] at hbig hsmall ⊢
  omega
theorem local_count {k n x t b B L W : ℕ} (hb : 0 < b) (ht : 2 ≤ t)
    (hL : 2*t*W + b ≤ L) (hB : b + 2*t*(L+W) ≤ B)
    (hc : b * 3^(t-2) < (band k n x L W).card) : Chunk k n x t b B := by
  obtain ⟨p,hp,hh⟩ := sourced hb ht hL hB hc
  exact ⟨p,fun i hi => (mem_filter.mp (hp i hi)).1,hh⟩
#print axioms local_count

lemma growth5 {u : ℕ} (hu : 4 ≤ u) : 56*u+1 ≤ (5:ℕ)^u := by
  induction u,hu using Nat.le_induction with
  | base => decide
  | succ u hu ih => rw [pow_succ 5 u]; omega

lemma dense_budget {b u : ℕ} (hu : 4 ≤ u) :
    2*(14*u)*base b (10*u) + b ≤ base b (12*u) ∧
    b + 2*(14*u)*(base b (12*u)+base b (10*u)) ≤ base b (13*u) := by
  have hg := growth5 hu
  have hm : ∀ i : ℕ, b ≤ base b i := fun i => Nat.le_mul_of_pos_right _ (by positivity)
  have hstep : ∀ i : ℕ, (56*u+1)*base b i ≤ base b (i+u) := by
    intro i
    rw [base_add,mul_comm]
    exact Nat.mul_le_mul_left _ hg
  constructor
  · refine le_trans ?_ ((hstep (10*u)).trans (base_mono b (by omega : 10*u+u ≤ 12*u)))
    nlinarith only [hm (10*u),Nat.zero_le (u*base b (10*u))]
  · rw [show 13*u=12*u+u by omega]
    refine le_trans ?_ (hstep (12*u))
    have hh := Nat.mul_le_mul_left u (base_mono b (by omega : 10*u ≤ 12*u))
    nlinarith only [hh,hm (12*u)]

def Rich (k n x b u : ℕ) : Prop :=
  b*3^(14*u-2) < (band k n x (base b (12*u)) (base b (10*u))).card

theorem rich_chunk {k n x b u : ℕ} (hb : 0 < b) (hu : 4 ≤ u) (hr : Rich k n x b u) :
    Chunk k n x (14*u) b (base b (13*u)) :=
  local_count hb (by omega) (dense_budget hu).1 (dense_budget hu).2 hr

/-- Earlier groups, one dense window, and any later ordinary windows can be spliced. -/
theorem mixed {k n x s g u : ℕ} (hk : 20 ≤ k) (hs : k ≤ s) (hu : 4 ≤ u)
    (hr : Rich k n x (base s (6*g)) u) (l : ℕ) :
    Path k n x
      (score k n x s g + 14*u + Ordinary k n x (base s (6*g+13*u)) l)
      (base s (6*g+13*u+l)) := by
  have hb : 0 < base s (6*g) := by
    have : 0 < s := by omega
    unfold base; positivity
  have step := append (scored (g:=g) hs) (rich_chunk hb hu hr)
  rw [base_add s (6*g+13*u) l,base_add s (6*g) (13*u)]
  exact plain step

def blockSize (k : ℕ) := (k+41)/42

lemma whole_budget {k : ℕ} (hk : 169 ≤ k) :
    4 ≤ blockSize k ∧ k/3 ≤ 14*blockSize k ∧ base k (13*blockSize k) ≤ 2^k := by
  let u := blockSize k
  have hu : 5 ≤ u := by unfold u blockSize; omega
  have hg : ∀ j ≥ 5, 42*j ≤ (2:ℕ)^(2*j) := by
    intro j hj
    induction j,hj using Nat.le_induction with
    | base => decide
    | succ j hj ih => rw [mul_add 2 j 1,pow_add]; omega
  have h1 : k ≤ 2^(2*u) := le_trans (by unfold u blockSize; omega) (hg u hu)
  have h2 : 5^(13*u) ≤ (2:ℕ)^(31*u) := by
    rw [pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  refine ⟨by unfold blockSize; omega,by unfold blockSize; omega,(Nat.mul_le_mul h1 h2).trans ?_⟩
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold u blockSize; omega)

theorem one_band {k n : ℕ} (hk : 169 ≤ k) (hn : 2^k ≤ n)
    (hc : k * 3^(k/3-2) <
      (band k n 0 (base k (12*blockSize k)) (base k (10*blockSize k))).card) :
    target k n := by
  obtain ⟨hu,ht,hB⟩ := whole_budget hk
  obtain ⟨h1,h2⟩ := dense_budget (b:=k) hu
  have h3 : 2*(k/3)*base k (10*blockSize k)+k ≤ base k (12*blockSize k) :=
    le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left 2 ht)) _) h1
  have h4 := le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left 2 ht)) _) h2
  obtain ⟨p,hp,hs,he⟩ := local_count (by omega : 0 < k) (by omega : 2 ≤ k/3) h3 h4 hc
  exact zero hn (hB.trans hn) ⟨p,hp,by omega,he⟩

#print axioms rich_chunk
#print axioms mixed
#print axioms one_band

namespace Example

lemma pair {p : ℕ}
    (hp : 5 ≤ p ∧ p < 4194304 ∧ Nat.Prime p ∧ Nat.Prime (16410968-p)) :
    p ∈ pairs 23 16410968 :=
  mem_filter.mpr ⟨mem_range.mpr hp.2.1,hp.1,hp.2.2⟩

theorem seven : Seven 23 16410968 0 210 := by
  intro i hi
  interval_cases i
  · exact ⟨131317,pair (by norm_num),by decide,by decide,481,by unfold Level; decide,by decide⟩
  · exact ⟨202291,pair (by norm_num),by decide,by decide,741,by unfold Level; decide,by decide⟩
  · exact ⟨144961,pair (by norm_num),by decide,by decide,531,by unfold Level; decide,by decide⟩
  · exact ⟨169531,pair (by norm_num),by decide,by decide,621,by unfold Level; decide,by decide⟩
  · exact ⟨154789,pair (by norm_num),by decide,by decide,567,by unfold Level; decide,by decide⟩
  · exact ⟨132679,pair (by norm_num),by decide,by decide,486,by unfold Level; decide,by decide⟩
  · exact ⟨199021,pair (by norm_num),by decide,by decide,729,by unfold Level; decide,by decide⟩

def fac (p : ℕ) := ([2, 11, 2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2, 5, 2, 3, 2, 3, 2, 157, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 71, 2, 3, 2, 5, 2, 13, 2, 3, 2, 3, 2, 11, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 107, 2, 3, 2, 5, 2, 11, 2, 3, 2, 3, 2, 5, 2, 3, 2, 7, 2, 17, 2, 3, 2, 3, 2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2, 17, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 11, 2, 3, 2, 17, 2, 5, 2, 3, 2, 7, 2, 293, 2, 3, 2, 5, 2, 251, 2, 3, 2, 11, 2, 7, 2, 3, 2, 3, 2, 41, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 19, 2, 3, 2, 5, 2, 4051, 2, 3, 2, 7, 2, 5, 2, 3, 2, 13, 2, 13, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 17, 2, 3, 2, 5, 2, 727, 2, 3, 2, 3, 2, 13, 2, 3, 2, 11, 2, 11, 2, 3, 2, 7, 2, 5, 2, 3, 2, 3, 2] : List ℕ).getD (p-210) 0

lemma checked : ∀ p ∈ Icc 210 420, 1 < fac p ∧
    ((fac p < p ∧ fac p ∣ p) ∨ (fac p < 16410968-p ∧ fac p ∣ 16410968-p)) := by
  decide +kernel

lemma empty : ¬Hit 23 16410968 0 (base 210 0) (top 210 0) := by
  rintro ⟨p,hp,hl,hu⟩
  obtain ⟨_,_,hpr,hq⟩ := mem_filter.mp hp
  rw [Nat.dist_eq_sub_of_le (Nat.zero_le _),Nat.sub_zero] at hl hu
  have hmem : p ∈ Icc 210 420 := mem_Icc.mpr ⟨hl,hu⟩
  obtain ⟨hg,h⟩ := checked p hmem
  rcases h with ⟨hs,hd⟩|⟨hs,hd⟩
  · have := hpr.eq_one_or_self_of_dvd _ hd
    omega
  · have := hq.eq_one_or_self_of_dvd _ hd
    omega

theorem comparison :
    (2:ℕ)^23 ≤ 16410968 ∧ 16410968 < 2*2^23 ∧ Even 16410968 ∧
    base 210 7 ≤ 16410968 ∧ 16410968 < base 210 8 ∧
    Ordinary 23 16410968 0 210 7 < 23/3 ∧
    23/3 ≤ score 23 16410968 0 210 1 ∧ target 23 16410968 := by
  have hs : 23/3 ≤ score 23 16410968 0 210 1 := by
    have h0 : base 210 (6*0) = 210 := by decide
    rw [score,sum_range_one,h0,credit,ite_eq_left seven]
  refine ⟨by decide,by decide,by decide,by decide,by decide,?_,hs,
    at_zero (by decide) (by decide) (by decide) hs⟩
  have h0 : 0 ∈ missing 23 16410968 0 (base 210) (top 210) 7 :=
    mem_filter.mpr ⟨mem_range.mpr (by decide),empty⟩
  have hh := card_pos.mpr ⟨0,h0⟩
  have he := partition 23 16410968 0 (base 210) (top 210) 7
  unfold Ordinary
  omega

end Example
#print axioms Example.comparison

def limit (k : ℕ) := k*3^(k/3-2)
def scale (k : ℕ) := 128*(k+1)^4*3^(k/3-2)
def idx (k : ℕ) := Nat.log 2 (scale k) + 1
def lower (k : ℕ) := 2^(idx k)
def width (k : ℕ) := lower k / (k+1)

lemma scale_bounds (k : ℕ) : scale k < lower k ∧ lower k ≤ 2*scale k := by
  refine ⟨Nat.lt_pow_succ_log_self (by decide) _,?_⟩
  unfold lower idx
  rw [pow_succ,mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by unfold scale; positivity))

lemma cheaper {k : ℕ} (hk : 2200 ≤ k) : lower k ≤ threshold k := by
  refine (scale_bounds k).2.trans ?_
  have hd : 256*(k+1) ≤ 2*(k/3)*k := by
    have h : 512 ≤ 2*(k/3) := by omega
    have := Nat.mul_le_mul_right k h
    omega
  have hc : 256*(k+1)^4 ≤ cost k (k/3) := by
    calc
      _ = (k+1)*((256*(k+1))*((k+1)*(k+1))) := by ring
      _ ≤ (k+1)*((2*(k/3)*k)*((4*(k/3)+5)*(8*(k/3)+2*k+1))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul hd (Nat.mul_le_mul (by omega) (by omega)))
      _ = _ := by unfold cost; ring
  unfold scale threshold
  rw [← mul_assoc,← mul_assoc]
  exact Nat.mul_le_mul_right _ hc

set_option exponentiation.threshold 1024 in
lemma window_range {k : ℕ} (hk : 2200 ≤ k) :
    720 ≤ idx k ∧ 2*lower k ≤ 2^(17*(k/18)) ∧
    6*(k+1)*lower k ≤ 2^k := by
  let a := k/18
  have ha : 20 ≤ a := by unfold a; omega
  have h0 := growth ha
  have h1 : 8*(k+1) ≤ 2^a := by unfold a at *; omega
  have h2 : 512*(k+1)^4 ≤ 2^(4*a) := by
    have hh := Nat.pow_le_pow_left h1 4
    rw [mul_pow,← pow_mul,mul_comm a 4] at hh
    exact (Nat.mul_le_mul_right _ (by decide : (512:ℕ) ≤ 8^4)).trans hh
  have h3 : 3^(k/3-2) ≤ (2:ℕ)^(13*a) := by
    calc
      _ ≤ 4^(k/3-2) := Nat.pow_le_pow_left (by decide) _
      _ = 2^(2*(k/3-2)) := by rw [pow_mul,show (2:ℕ)^2=4 by decide]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by unfold a; omega)
  have h4 : 2*lower k ≤ 2^(17*a) := by
    refine (Nat.mul_le_mul_left 2 (scale_bounds k).2).trans ?_
    calc
      _ = 512*(k+1)^4*3^(k/3-2) := by unfold scale; ring
      _ ≤ 2^(4*a)*2^(13*a) := Nat.mul_le_mul h2 h3
      _ = _ := by rw [← pow_add,show 4*a+13*a=17*a by omega]
  refine ⟨?_,h4,?_⟩
  · have h5 : 2^720 ≤ scale k := by
      unfold scale
      refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by positivity))
      exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 720 ≤ k/3-2)).trans
        (Nat.pow_le_pow_left (by decide) _)
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (h5.trans (scale_bounds k).1.le)
  · have h5 : lower k ≤ 2^(17*a) := by omega
    refine (Nat.mul_le_mul (by omega : 6*(k+1) ≤ 2^a) h5).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold a; omega)

lemma upper_supply {k : ℕ} (hk : 2200 ≤ k) :
    2*(k+1)*(16*(k+1)*limit k) < (upper (lower k)).card := by
  obtain ⟨hj,_,hw⟩ := window_range hk
  have hcnt := upper_card (a:=idx k/18) (k:=idx k) (by omega) (by omega) (by omega)
  have hjk : idx k ≤ k := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    change lower k ≤ 2^k
    exact le_trans (Nat.le_mul_of_pos_left _ (by positivity)) hw
  apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ 2*(idx k+1))
  refine lt_of_lt_of_le ?_ hcnt
  refine lt_of_le_of_lt ?_ (scale_bounds k).1
  calc
    _ ≤ (2*(k+1)*(16*(k+1)*((k+1)*3^(k/3-2)))) * (2*(k+1)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_right _ (Nat.le_succ _)))) (by omega)
    _ = 64*(k+1)^4*3^(k/3-2) := by ring
    _ ≤ scale k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
#print axioms cheaper
#print axioms upper_supply

lemma width_info {k : ℕ} (hk : 2200 ≤ k) :
    k+1 ≤ width k ∧ (k+1)*width k ≤ lower k ∧ lower k ≤ 2*(k+1)*width k := by
  have h0 : (k+1)^2 ≤ lower k := by
    refine le_trans ?_ (scale_bounds k).1.le
    unfold scale
    exact (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 4)).trans
      ((Nat.le_mul_of_pos_left _ (by decide : 0 < 128)).trans (Nat.le_mul_of_pos_right _ (by positivity)))
  have hw : k+1 ≤ width k := by
    rw [sq] at h0
    exact (Nat.le_div_iff_mul_le (by omega)).mpr h0
  have h1 : lower k < (k+1)*(width k+1) := Nat.lt_mul_div_succ _ (by omega)
  have h2 : k+1 ≤ (k+1)*width k := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨hw,Nat.mul_div_le _ _,?_⟩
  rw [mul_add,mul_one] at h1
  rw [mul_assoc]
  omega

structure Patch (k : ℕ) (L : ℕ) (P : Finset ℕ) : Prop where
  small : P ⊆ smallPrimes (k/18)
  span : ∀ p ∈ P, L ≤ p ∧ p < L+width k
  low : 2*(k/3)*width k+k ≤ L
  cap : k+2*(k/3)*(L+width k) ≤ 2^k
  plenty : 16*(k+1)*limit k < P.card
  location : lower k ≤ L ∧ L ≤ 2*lower k

theorem fixed_patch {k : ℕ} (hk : 2200 ≤ k) : ∃ L P, Patch k L P := by
  let W := width k
  let M := lower k
  let f := fun p : ℕ => (p-(M+1))/W
  obtain ⟨hw,hwm,hmw⟩ := width_info hk
  change k+1 ≤ W at hw
  change (k+1)*W ≤ M at hwm
  change M ≤ 2*(k+1)*W at hmw
  have hm : W ≤ M := le_trans (Nat.le_mul_of_pos_left _ (by positivity)) hwm
  have hmap : ∀ p ∈ upper M, f p ∈ range (2*(k+1)) := by
    intro p hp
    have h := mem_range.mp (mem_filter.mp hp).1
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul (by omega : 0 < W)).mpr (by omega))
  obtain ⟨i,_,hi⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (n:=16*(k+1)*limit k) hmap (by rw [card_range]; exact upper_supply hk)
  let P := (upper M).filter (fun p => f p = i)
  let L := M+1+i*W
  have hspan : ∀ p ∈ P, L ≤ p ∧ p < L+W := by
    intro p hp
    obtain ⟨hu,hi⟩ := mem_filter.mp hp
    have h := (mem_filter.mp hu).2.2
    have hlo := Nat.div_mul_le_self (p-(M+1)) W
    have hhi := Nat.lt_mul_div_succ (p-(M+1)) (by omega : 0 < W)
    unfold f at hi
    rw [hi] at hlo hhi
    rw [mul_add,mul_one,mul_comm W i] at hhi
    unfold L
    omega
  have hl : M ≤ L := by unfold L; omega
  have hu : L ≤ 2*M := by
    obtain ⟨p,hp⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hi)
    have h := (hspan p hp).1
    have := mem_range.mp (mem_filter.mp (mem_filter.mp hp).1).1
    omega
  obtain ⟨_,hh,hcap⟩ := window_range hk
  change 2*M ≤ _ at hh
  change 6*(k+1)*M ≤ _ at hcap
  refine ⟨L,P,?_,hspan,?_,?_,hi,hl,hu⟩
  · intro p hp
    obtain ⟨hp',_⟩ := mem_filter.mp hp
    obtain ⟨hr,hpr,hgt⟩ := mem_filter.mp hp'
    have h := mem_range.mp hr
    exact mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨by omega,hpr⟩,fun h' => by
      have := mem_range.mp h'; omega⟩
  · change 2*(k/3)*W+k ≤ L
    have h := Nat.mul_le_mul_right W (by omega : 2*(k/3)+1 ≤ k+1)
    rw [add_mul,one_mul] at h
    omega
  · change k+2*(k/3)*(L+W) ≤ _
    have h := Nat.mul_le_mul (by omega : 2*(k/3) ≤ k+1) (by omega : L+W ≤ 3*M)
    nlinarith only [h,hcap,hw,hm,Nat.zero_le (k*M)]
#print axioms fixed_patch

def Inside (k n L W : ℕ) : Prop :=
  ∃ p : ℕ → ℕ, (∀ i < k/3, p i ∈ band k n 0 L W) ∧
    ∀ f g : ℕ → ℕ, (∀ i < k/3, f i < 3 ∧ g i < 3) → (∃ i < k/3, f i ≠ g i) →
      k ≤ Nat.dist (code n (k/3) p f) (code n (k/3) p g) ∧
      Nat.dist (code n (k/3) p f) (code n (k/3) p g) + k ≤ n

lemma inside_band {k n L W : ℕ} (hk : 20 ≤ k) (hn : 2^k ≤ n)
    (hL : 2*(k/3)*W+k ≤ L) (hc : k+2*(k/3)*(L+W) ≤ 2^k)
    (h : limit k < (band k n 0 L W).card) : Inside k n L W := by
  obtain ⟨p,hp,hs,hsep⟩ := sourced (by omega : 0 < k) (by omega : 2 ≤ k/3) hL hc h
  have hb : ∀ i < k/3, p i ≤ n := by
    intro i hi
    have := mem_range.mp (mem_filter.mp (mem_filter.mp (hp i hi)).1).1
    omega
  have hr : Raw k n 0 (k/3) (2^k) p :=
    ⟨fun i hi => (mem_filter.mp (hp i hi)).1,by omega,hsep⟩
  refine ⟨p,hp,bridge (lt_of_lt_of_le (by positivity) hn) hb ?_⟩
  intro c hh he z
  by_cases hz : z=0
  · simpa [hz,shift] using hsep c hh he
  have hsmall := bound hr hh
  simp only [shift,Nat.cast_zero,sub_zero] at hsmall
  have hbig : (n:ℤ) ≤ |(n:ℤ)*z| := by
    rw [abs_mul,Nat.abs_cast]
    exact le_mul_of_one_le_right (by positivity) (by rw [abs_eq_max_neg]; omega)
  simp only [abs_eq_max_neg] at hsmall hbig ⊢
  omega

lemma original {k n L W : ℕ} (h : Inside k n L W) : target k n := by
  obtain ⟨p,hp,hsep⟩ := h
  refine ⟨p,?_,hsep⟩
  intro i hi
  obtain ⟨h1,h2,h3⟩ := mem_filter.mp (mem_filter.mp (hp i hi)).1
  exact ⟨h2,mem_range.mp h1,h3⟩

def pool (k L : ℕ) :=
  (range (2*2^k)).filter fun n => 2^k ≤ n ∧ Even n ∧ limit k < (band k n 0 L (width k)).card

def slice (k n : ℕ) (P : Finset ℕ) :=
  (P ×ˢ high (k/18) k).filter fun u => u.1 + u.2 = n

lemma slice_info {k n L : ℕ} {P : Finset ℕ} (hk : 2200 ≤ k) (h : Patch k L P)
    {u : ℕ × ℕ} (hu : u ∈ slice k n P) :
    u.1 ∈ band k n 0 L (width k) ∧ 2^k ≤ n ∧ n < 2*2^k ∧ Even n := by
  obtain ⟨hp,he⟩ := mem_filter.mp hu
  obtain ⟨hp1,hp2⟩ := mem_product.mp hp
  have hr : u ∈ row (k/18) k n := mem_filter.mpr ⟨mem_product.mpr ⟨h.small hp1,hp2⟩,he⟩
  obtain ⟨hpair,hrest⟩ := row_info (by omega) (by omega) hr
  exact ⟨mem_filter.mpr ⟨hpair,by simpa using h.span _ hp1⟩,hrest⟩

lemma slice_bound {k n L : ℕ} {P : Finset ℕ} (hk : 2200 ≤ k) (h : Patch k L P) :
    (slice k n P).card ≤ limit k + if n ∈ pool k L then P.card else 0 := by
  have hj : Set.InjOn Prod.fst (slice k n P : Set (ℕ × ℕ)) := by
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
    have hcnt : (slice k n P).card ≤ (band k n 0 L (width k)).card :=
      card_le_card_of_injOn Prod.fst (fun _ hu => (slice_info hk h hu).1) hj
    obtain ⟨u,hu⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hf)
    obtain ⟨_,hlo,hhi,he⟩ := slice_info hk h hu
    exact hb (mem_filter.mpr ⟨mem_range.mpr hhi,hlo,he,hf.trans_le hcnt⟩)

theorem many_in_patch {k L : ℕ} {P : Finset ℕ} (hk : 2200 ≤ k) (h : Patch k L P) :
    2^k ≤ (pool k L).card * (8*(k+1)) := by
  let U := range (2*2^k)
  have hm : Set.MapsTo (fun u : ℕ × ℕ => u.1+u.2)
      (↑(P ×ˢ high (k/18) k) : Set (ℕ × ℕ)) (U : Set ℕ) := by
    intro u hu
    have hf : u ∈ slice k (u.1+u.2) P := mem_filter.mpr ⟨hu,rfl⟩
    exact mem_range.mpr (slice_info hk h hf).2.2.1
  have hsum : P.card * (high (k/18) k).card = ∑ n ∈ U, (slice k n P).card := by
    rw [← card_product]
    exact card_eq_sum_card_fiberwise hm
  have hsub : pool k L ⊆ U := filter_subset _ _
  have ht : P.card * (high (k/18) k).card ≤ (2*2^k)*limit k + (pool k L).card * P.card := by
    rw [hsum]
    refine (sum_le_sum (s:=U) (fun _ _ => slice_bound hk h)).trans ?_
    rw [sum_add_distrib, ← sum_filter, show U.filter (fun n => n ∈ pool k L) = pool k L by
      ext n
      exact mem_filter.trans (and_iff_right_of_imp (fun h => hsub h))]
    simp [U]
  have h4 := Nat.mul_le_mul_right (2^k) h.plenty.le
  have h5 := Nat.mul_le_mul_left P.card
    (high_many (a:=k/18) (k:=k) (by omega) (by omega) (by omega))
  have h6 := Nat.mul_le_mul_right (4*(k+1)) ht
  have hp : 0 < P.card := lt_of_le_of_lt (Nat.zero_le _) h.plenty
  apply le_of_mul_le_mul_left _ hp
  nlinarith only [h4,h5,h6]

theorem common_interval (k : ℕ) (hk : 2200 ≤ k) :
    ∃ L, lower k ≤ L ∧ L ≤ 2*lower k ∧ width k ≤ threshold k ∧
      2^k ≤ (pool k L).card * (8*(k+1)) ∧
      ∀ n ∈ pool k L, 2^k ≤ n ∧ n < 2*2^k ∧ Even n ∧
        limit k < (band k n 0 L (width k)).card ∧
        (band k n 0 L (width k)).card ≤ threshold k ∧
        Inside k n L (width k) ∧ target k n := by
  obtain ⟨L,P,h⟩ := fixed_patch hk
  have hw : width k ≤ threshold k := (Nat.div_le_self _ _).trans (cheaper hk)
  refine ⟨L,h.location.1,h.location.2,hw,many_in_patch hk h,?_⟩
  intro n hn
  obtain ⟨hr,hn',he,hb⟩ := mem_filter.mp hn
  have hi := inside_band (by omega) hn' h.low h.cap hb
  refine ⟨hn',mem_range.mp hr,he,hb,?_,hi,original hi⟩
  have hsub : band k n 0 L (width k) ⊆ Ico L (L+width k) :=
    fun _ hp => mem_Ico.mpr (by simpa using (mem_filter.mp hp).2)
  exact (card_le_card hsub).trans (by simpa [Nat.card_Ico] using hw)
#print axioms inside_band
#print axioms many_in_patch
#print axioms common_interval

def Fits (x b i p : ℕ) : Prop :=
  625*b ≤ Nat.dist x p ∧ Nat.dist x p ≤ 1116*b ∧
    ∃ r : ℤ, Level r i ∧ |50*shift x p - 65*(b:ℤ)*r| ≤ b

def Lacks (k n x b i : ℕ) : Prop := ¬ ∃ p ∈ pairs k n, Fits x b i p

noncomputable def weak (k n x s g : ℕ) :=
  (range g).filter fun i => ¬ Seven k n x (base s (6*i))

def Requested (k n x s g p : ℕ) : Prop :=
  ∃ i ∈ weak k n x s g, ∃ j < 7,
    Lacks k n x (base s (6*i)) j ∧ Fits x (base s (6*i)) j p

def Screen (k n x s g R lo : ℕ) (S : Finset ℕ) : Prop :=
  2 ≤ R ∧ ∀ p ∈ S, 5 ≤ p ∧ p < 2^k/2 ∧ p.Prime ∧ lo ≤ p ∧ p ≤ lo+2*R ∧
    Requested k n x s g p ∧ Sifted n R p

theorem screened {k n x s g R lo : ℕ} {S : Finset ℕ} (hn : 2^k ≤ n)
    (hs : Screen k n x s g R lo S) : S.card ≤ (divisors n R).card := by
  let f := fun p => (n-p).minFac
  have hf : ∀ p ∈ S, (f p).Prime ∧ R < f p ∧ f p ≤ n.sqrt ∧ p ≡ n [MOD f p] := by
    intro p hp
    obtain ⟨hp5,hpk,hpr,_,_,⟨i,_,j,_,hmiss,hfit⟩,hsift⟩ := hs.2 p hp
    have hcomp : ¬(n-p).Prime :=
      fun h => hmiss ⟨p,mem_filter.mpr ⟨mem_range.mpr hpk,hp5,hpr,h⟩,hfit⟩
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

theorem weak_cost (k n x s g : ℕ) :
    7*g ≤ score k n x s g + 7*(weak k n x s g).card := by
  unfold weak score
  rw [card_filter,mul_sum,← sum_add_distrib]
  refine le_trans (by simp [mul_comm] : 7*g ≤ ∑ _ ∈ range g, (7:ℕ)) (sum_le_sum ?_)
  intro i _
  unfold credit
  split_ifs <;> omega

theorem failure_profile {k n s g : ℕ} (hk : 20 ≤ k) (hn : 2^k ≤ n)
    (hs : k ≤ s) (hb : base s (6*g) ≤ n) (hf : ¬target k n) :
    (∀ L W, 2*(k/3)*W + k ≤ L → k+2*(k/3)*(L+W) ≤ 2^k →
      (band k n 0 L W).card ≤ limit k) ∧
    6*g + 1 + (∑ i ∈ range g, extra k n 0 (base s (6*i))) ≤
      k/3 + (missing k n 0 (base s) (top s) (6*g)).card ∧
    7*g+1 ≤ k/3 + 7*(weak k n 0 s g).card ∧
    (∀ i ∈ weak k n 0 s g, ∃ j < 7, Lacks k n 0 (base s (6*i)) j) ∧
    (∀ R lo S, Screen k n 0 s g R lo S → S.card ≤ (divisors n R).card) := by
  have hv : score k n 0 s g < k/3 :=
    lt_of_not_ge fun h => hf (at_zero hn hs hb h)
  refine ⟨?_,?_,by have := weak_cost k n 0 s g; omega,?_,fun _ _ _ h => screened hn h⟩
  · intro L W hL hB
    exact le_of_not_gt (fun h => hf (original (inside_band hk hn hL hB h)))
  · rw [exact_gain] at hv
    unfold Ordinary at hv
    have := partition k n 0 (base s) (top s) (6*g)
    omega
  intro i hi
  by_contra! h
  apply (mem_filter.mp hi).2
  intro j hj
  exact not_not.mp (h j hj)

lemma compact {k L : ℕ} (hL : lower k ≤ L) {y z n : ℕ}
    (hy : y ∈ band k n 0 L (width k)) (hz : z ∈ band k n 0 L (width k)) : z < 2*y := by
  have hw : width k ≤ L := (Nat.div_le_self _ _).trans hL
  have := (mem_filter.mp hy).2
  have := (mem_filter.mp hz).2
  omega
#print axioms failure_profile
#print axioms compact

def Supply (k n x t B : ℕ) : Prop :=
  (∃ s g, k ≤ s ∧ B = base s (6*g) ∧ t ≤ score k n x s g) ∨
  (∃ s g u l, k ≤ s ∧ 4 ≤ u ∧ B = base s (6*g+13*u+l) ∧
    Rich k n x (base s (6*g)) u ∧
    t ≤ score k n x s g + 14*u + Ordinary k n x (base s (6*g+13*u)) l)

theorem supply_path {k n x t B : ℕ} (hk : 20 ≤ k) (h : Supply k n x t B) : Path k n x t B := by
  rcases h with ⟨s,g,hs,rfl,hc⟩|⟨s,g,u,l,hs,hu,rfl,hr,hc⟩
  · exact trim (scored hs) hc
  · exact trim (mixed hk hs hu hr l) hc

def Evidence (k n : ℕ) : Prop :=
  (∃ L W, 2*(k/3)*W+k ≤ L ∧ k+2*(k/3)*(L+W) ≤ 2^k ∧
    limit k < (band k n 0 L W).card) ∨
  (∃ B, B ≤ n ∧ Supply k n 0 (k/3) B) ∨
  (∃ x ∈ pairs k n, ∃ B, Away n x (k/3) B ∧ Supply k n x (k/3-1) B)

theorem evidence_target {k n : ℕ} (hk : 20 ≤ k) (hn : 2^k ≤ n)
    (h : Evidence k n) : target k n := by
  rcases h with ⟨L,W,hL,hB,hc⟩|⟨B,hB,hs⟩|⟨x,hx,B,hB,hs⟩
  · exact original (inside_band hk hn hL hB hc)
  · exact zero hn hB (supply_path hk hs)
  · have ht : k/3-1+1=k/3 := by omega
    exact pivot hn ht hx (by rw [ht]; exact hB) (supply_path hk hs)

theorem reduction
    (h : ∀ k ≥ 20, ∀ n, 2^k ≤ n → n < 2*2^k → Even n → Evidence k n) :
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

lemma shifted {k : ℕ} (hk : 120 ≤ k) :
    k ≤ 2^(k/15) ∧ base (2^(k/15)) (6*(k/15)) ≤ 2^k := by
  have hg : ∀ j : ℕ, 8 ≤ j → 15*(j+1) ≤ 2^j := by
    intro j hj
    induction j,hj using Nat.le_induction with
    | base => decide
    | succ j hj ih => rw [pow_succ 2 j]; omega
  have he : 5^(6*(k/15)) ≤ (2:ℕ)^(14*(k/15)) := by
    rw [pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  refine ⟨le_trans (by omega) (hg (k/15) (by omega)),(Nat.mul_le_mul_left (2^(k/15)) he).trans ?_⟩
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem high_failure {k n : ℕ} (hk : 120 ≤ k) (hn : 2^k ≤ n) (hf : ¬target k n) :
    6*(k/15)+1+(∑ i ∈ range (k/15), extra k n 0 (base (2^(k/15)) (6*i))) ≤
      k/3+(missing k n 0 (base (2^(k/15))) (top (2^(k/15))) (6*(k/15))).card ∧
    7*(k/15)+1 ≤ k/3 + 7*(weak k n 0 (2^(k/15)) (k/15)).card := by
  have h := failure_profile (by omega : 20 ≤ k) hn (shifted hk).1 ((shifted hk).2.trans hn) hf
  exact ⟨h.2.1,h.2.2.1⟩
#print axioms supply_path
#print axioms evidence_target
#print axioms reduction
#print axioms high_failure

end GN53.Packets
