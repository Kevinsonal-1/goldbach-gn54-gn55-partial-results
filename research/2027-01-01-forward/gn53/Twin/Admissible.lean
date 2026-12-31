import Mathlib
namespace GN53.Slots
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000

def localSet (n l : ℕ) := ((range l).erase 0).erase (n%l)
def admiss (n m : ℕ) := (range m).filter fun x =>
  ∀ l ∈ m.primeFactors, x % l ∈ localSet n l
def rad (m : ℕ) := ∏ l ∈ m.primeFactors, l

lemma local_card (n : ℕ) {l : ℕ} (hl : Nat.Prime l) :
    (localSet n l).card = if l ∣ n then l-1 else l-2 := by
  unfold localSet
  have h0 : 0 ∈ range l := mem_range.mpr hl.pos
  have he := card_erase_of_mem h0
  rw [card_range] at he
  split
  · rename_i hd
    rw [Nat.mod_eq_zero_of_dvd hd,erase_idem]
    exact he
  · rename_i hd
    have hne : n%l ≠ 0 := mt Nat.dvd_of_mod_eq_zero hd
    have hm : n%l ∈ (range l).erase 0 :=
      mem_erase.mpr ⟨hne,mem_range.mpr (Nat.mod_lt _ hl.pos)⟩
    rw [card_erase_of_mem hm,he]
    omega

lemma crt_unique {x y : ℕ} (S : Finset ℕ) (hs : ∀ l ∈ S, Nat.Prime l)
    (h : ∀ l ∈ S, x%l = y%l) : x ≡ y [MOD ∏ l ∈ S, l] := by
  induction S using Finset.induction_on with
  | empty => simp [Nat.ModEq, Nat.mod_one]
  | @insert l S hl ih =>
    have hp := hs l (mem_insert_self _ _)
    have hS : ∀ p ∈ S, Nat.Prime p := fun p i => hs p (mem_insert_of_mem i)
    have hc : l.Coprime (∏ p ∈ S, p) := Nat.Coprime.prod_right fun p i =>
      (Nat.coprime_primes hp (hS p i)).mpr (by rintro rfl; contradiction)
    rw [prod_insert hl,← Nat.modEq_and_modEq_iff_modEq_mul hc]
    exact ⟨h _ (mem_insert_self _ _),ih hS (fun p i => h p (mem_insert_of_mem i))⟩

-- Split x into a block index and the simultaneous residues. The full map
-- is injective and has equal finite cardinalities, hence is also onto.
theorem admiss_card (n m : ℕ) :
    (admiss n m).card = (m/rad m) * ∏ l ∈ m.primeFactors, (localSet n l).card := by
  let S := m.primeFactors
  let R := rad m
  let f : ℕ → ℕ × (∀ _l ∈ S, ℕ) := fun x => (x/R,fun l _ => x%l)
  let U := range (m/R) ×ˢ S.pi (fun l => range l)
  let V := range (m/R) ×ˢ S.pi (localSet n)
  have hp : ∀ l ∈ S, Nat.Prime l := fun _ hl => Nat.prime_of_mem_primeFactors hl
  have hR : 0 < R := prod_pos (fun l hl => (hp l hl).pos)
  have he : m/R*R = m := Nat.div_mul_cancel (Nat.prod_primeFactors_dvd m)
  have hf : Set.MapsTo f (range m : Set ℕ) (U : Set _) := by
    intro x hx
    refine mem_product.mpr ⟨mem_range.mpr ?_,mem_pi.mpr ?_⟩
    · exact (Nat.div_lt_iff_lt_mul hR).mpr (he.symm ▸ mem_range.mp hx)
    · intro l hl
      exact mem_range.mpr (Nat.mod_lt _ (hp l hl).pos)
  have hinj : Function.Injective f := by
    intro x y h
    obtain ⟨h1,h2⟩ := Prod.mk.inj h
    have hh : x%R = y%R := crt_unique S hp (fun l hl => congrFun (congrFun h2 l) hl)
    have ha := Nat.mod_add_div x R
    rw [h1,hh,Nat.mod_add_div] at ha
    exact ha.symm
  have heq : U.card = (range m).card := by
    unfold U
    rw [card_product,card_pi]
    simp only [card_range]
    exact he
  have onto := surjOn_of_injOn_of_card_le f hf hinj.injOn heq.le
  have hr : (admiss n m).image f = V := by
    ext v
    constructor
    · intro hv
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
      obtain ⟨hx,hx'⟩ := mem_filter.mp hx
      exact mem_product.mpr ⟨(mem_product.mp (hf hx)).1,mem_pi.mpr hx'⟩
    · intro hv
      have hu : v ∈ U := by
        obtain ⟨h1,h2⟩ := mem_product.mp hv
        refine mem_product.mpr ⟨h1,mem_pi.mpr ?_⟩
        intro l hl
        exact (mem_erase.mp (mem_erase.mp (mem_pi.mp h2 l hl)).2).2
      obtain ⟨x,hx,rfl⟩ := onto hu
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,mem_pi.mp (mem_product.mp hv).2⟩,rfl⟩
  rw [←card_image_of_injective _ hinj,hr]
  unfold V
  rw [card_product,card_range,card_pi]

def localRate (n l : ℕ) : ℝ :=
  if l ∣ n then 1 else 1-1/((l:ℝ)-1)

def localGain (n : ℕ) (S : Finset ℕ) := ∏ l ∈ S, localRate n l

lemma split_local (n : ℕ) {l : ℕ} (hl : Nat.Prime l) :
    ((localSet n l).card:ℝ) = ((l-1:ℕ):ℝ)*localRate n l := by
  rw [local_card n hl]
  have hh := hl.two_le
  have hr : (2:ℝ) ≤ l := by exact_mod_cast hh
  unfold localRate
  split
  · simp
  rw [Nat.cast_sub hh,Nat.cast_sub hl.pos,Nat.cast_one,Nat.cast_ofNat]
  have hne : (l:ℝ)-1 ≠ 0 := by linarith
  field_simp
  ring

theorem admiss_eq (n m : ℕ) :
    ((admiss n m).card:ℝ) = (m.totient:ℝ)*localGain n m.primeFactors := by
  rw [admiss_card n m,Nat.totient_eq_div_primeFactors_mul]
  unfold rad localGain
  rw [Nat.cast_mul,Nat.cast_prod,Nat.cast_mul,Nat.cast_prod,mul_assoc,←prod_mul_distrib]
  exact congrArg (_ * ·) (prod_congr rfl (fun _ h => split_local n (Nat.prime_of_mem_primeFactors h)))

#print axioms admiss_card
#print axioms admiss_eq
end
end GN53.Slots


