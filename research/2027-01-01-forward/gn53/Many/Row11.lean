import Mutual11
import Scale11
import Chen
-- Uses the half-open geometry from Geometry11 and the sibling's Chen.keep.
namespace GN53.Packets.Fresh
open Finset Chen
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

def Row (k n t : ℕ) (A : Finset ℕ) : Prop :=
  (∀ p∈A, p∈keep k n ∧ 5≤p ∧ p<2^k/2 ∧ order n p = t) ∧
  ∀ B : Finset ℕ, B ⊆ A → A.card ≤ 2*B.card →
    ∃ p : ℕ → ℕ, (∀ i<k/3,p i∈B) ∧ Mutual p (k/3) n ∧ ∀ r≥2^k, FullGap k r p

lemma keeps {k n p : ℕ} (hn : 2^k ≤ n) (hp : p ∈ keep k n) :
    4*len k < p ∧ p ≤ 5*len k ∧ order n p < 3 ∧ clean n (2^(k/9)) p := by
  obtain ⟨hp,ht⟩ := mem_filter.mp hp
  obtain ⟨hi,_,hq,_,hr⟩ := mem_filter.mp hp
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
  refine ⟨hl,hu,Nat.lt_succ_of_le ht,by omega,ht,?_⟩
  intro l hpr hle hd
  have hs := hr l ((Nat.mem_primeFactorsList (by omega)).mpr ⟨hpr,hd⟩)
  have hk : 0<k := by
    by_contra! h
    have : l ≤ 1 := by simpa [show k=0 by omega] using hle
    exact hpr.one_lt.not_ge this
  have hh := Nat.pow_le_pow_left hle 8
  rw [←pow_mul] at hh
  exact (Nat.pow_lt_pow_right (by decide : 1<2) (by omega : k/9*8<k)).not_ge (hn.trans (hs.trans hh))

theorem dense_row {k n : ℕ} (hk : 30000≤k) (hn : 2^k≤n) (hu : n<2*2^k)
    (hc : len k ≤ 128000*(k+1)^2*(keep k n).card) :
    ∃ t : ℕ, ∃ A : Finset ℕ, 1≤t ∧ t≤2 ∧ n ≤ (k+1)^7*A.card ∧ Row k n t A := by
  have h₀ : k+1 ≤ len k := by
    have h := (width_info (show 2200 ≤ k by omega)).1
    have := (arithmetic (show 2200 ≤ k by omega)).2.1
    have : width k ≤ lower k := Nat.div_le_self _ _
    omega
  have h₁ : len k < (k+1)*wide k := Nat.lt_mul_div_succ _ (by omega)
  have h₂ : (k+1)*wide k ≤ 2*len k := by
    have := Nat.mul_div_le (len k) (k+1)
    unfold wide
    rw [mul_add,mul_one]
    omega
  have hw : 0 < wide k := Nat.succ_pos _

  let f := fun p => (order n p,offset k p,p%k)
  let X := (range 3) ×ˢ (range (k+1)) ×ˢ (range k)
  have hmap : ∀ p∈keep k n, f p∈X := by
    intro p hp
    obtain ⟨hl,hu,ht,_⟩ := keeps hn hp
    exact mem_product.mpr ⟨mem_range.mpr ht,mem_product.mpr ⟨mem_range.mpr
      ((Nat.div_lt_iff_lt_mul hw).mpr (by omega)),mem_range.mpr (Nat.mod_lt _ (by omega))⟩⟩
  have hx : X.card = 3*((k+1)*k) := by simp [X]
  have hpos : 0<X.card := by rw [hx];positivity
  have hne : 0<(keep k n).card := Nat.pos_of_mul_pos_left ((by omega : 0<len k).trans_le hc)
  obtain ⟨⟨t,i,v⟩,hm,hh⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (n:=((keep k n).card-1)/X.card) hmap (by
      have := Nat.mul_div_le ((keep k n).card-1) X.card
      omega)
  let A := (keep k n).filter fun p => f p=(t,i,v)
  have hd : (keep k n).card ≤ 3*((k+1)*k)*A.card := by
    rw [←hx]
    have := (Nat.div_lt_iff_lt_mul hpos).mp hh
    rw [mul_comm]
    change (keep k n).card-1 < A.card * X.card at this
    omega
  have hi := (mem_product.mp (mem_product.mp hm).2).1
  have hi' : i < k+1 := mem_range.mp hi
  let L := 4*len k+i*wide k
  have hsmall : L+wide k ≤ 6*len k := by
    have := Nat.mul_le_mul_right (wide k) (show i+1 ≤ k+1 by omega)
    rw [add_mul,one_mul] at this
    unfold L; omega
  have htop := (arithmetic (show 2200 ≤ k by omega)).2.2
  have h₃ := Nat.mul_le_mul_right (wide k) (show 2*(k/3) ≤ k+1 by omega)
  have h₄ := Nat.mul_le_mul (show 2*(k/3) ≤ k+1 by omega) hsmall
  have h₅ := Nat.le_mul_of_pos_left (len k) (show 0 < k+1 by omega)
  have hf : 2*(k/3)*wide k+k ≤ L ∧ k+2*(k/3)*(L+wide k) ≤ 2^k :=
    ⟨by unfold L; omega,by linarith only [h₄,h₅,htop,h₀]⟩

  have spec (p : ℕ) (hp : p∈A) :
      (p∈keep k n ∧ 5≤p ∧ p<2^k/2 ∧ order n p=t) ∧
      (L ≤ p ∧ p < L+wide k) ∧ p%k=v := by
    obtain ⟨ht,he⟩ := mem_filter.mp hp
    obtain ⟨hl,hu,_⟩ := keeps hn ht
    obtain ⟨he₁,he₂⟩ := Prod.mk.inj he
    obtain ⟨he,he₃⟩ := Prod.mk.inj he₂
    have h₈ := Nat.le_mul_of_pos_left (len k) (by omega : 0 < k+1)
    refine ⟨⟨ht,by omega,?_,he₁⟩,?_,he₃⟩
    · linarith only [hu,htop,h₀,h₈, Nat.div_add_mod (2^k) 2, Nat.mod_lt (2^k) (by decide : 0<2)]
    unfold offset at he
    have h₆ := Nat.div_mul_le_self (p-4*len k) (wide k)
    have h₇ := Nat.lt_mul_div_succ (p-4*len k) hw
    rw [he] at h₆ h₇
    rw [mul_add,mul_one,mul_comm (wide k)] at h₇
    unfold L
    omega

  obtain ⟨p,hp⟩ := card_pos.mp (show 0<A.card by by_contra! h;rw [show A.card=0 by omega,mul_zero] at hd;omega)
  obtain ⟨hkeep,_,_,ht⟩ := (spec _ hp).1
  have hgt := (mem_filter.mp (mem_filter.mp hkeep).1).2.2.1
  have hl : 0<order n p := List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil _).mpr hgt)
  have hh' := (keeps hn hkeep).2.2.1
  have big (B : Finset ℕ) (hb : A.card ≤ 2*B.card) : n≤(k+1)^7*B.card :=
    density hk hu hc (hd.trans ((Nat.mul_le_mul_left _ hb).trans_eq (by ring)))
  refine ⟨t,A,by omega,by omega,big A (by omega),fun p hp => (spec _ hp).1,?_⟩
  intro B hb hh
  exact mutual_gap (by omega : 2200 ≤ k) hf (fun p hp => (spec p (hb hp)).2)
    (root_pick hk hn (big B hh) (fun p hp => (keeps hn (spec p (hb hp)).1.1).2.2.2))

#print axioms keeps
#print axioms dense_row
end
end GN53.Packets.Fresh
