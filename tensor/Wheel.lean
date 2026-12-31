import Round5
namespace GN55
open Finset
noncomputable section

def slots6 (l p q : ℕ) := ((range l).erase (p%l)).erase (q%l)
def free6 (l p q : ℕ) := if p%l = q%l then l-1 else l-2
def wheel6 (P : Finset ℕ) := ∏ l ∈ P, l

theorem slots_count {l : ℕ} (hl : l.Prime) (p q : ℕ) :
    (slots6 l p q).card = free6 l p q := by
  have hp := mem_range.mpr (Nat.mod_lt p hl.pos)
  have hq := mem_range.mpr (Nat.mod_lt q hl.pos)
  unfold slots6 free6
  split_ifs with h
  · rw [h,erase_eq_of_notMem (notMem_erase _ _),card_erase_of_mem hq,card_range]
  · rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm h,hq⟩),card_erase_of_mem hp,card_range]
    omega

theorem wheel_cong {P : Finset ℕ} (hp : ∀ l ∈ P, Nat.Prime l) {a b : ℕ}
    (h : ∀ l ∈ P, a ≡ b [MOD l]) : a ≡ b [MOD wheel6 P] := by
  unfold wheel6
  induction P using Finset.induction_on with
  | empty => simp [Nat.ModEq,Nat.mod_one]
  | @insert l P hl ih =>
    have hp' (r : ℕ) (hr : r ∈ P) : r.Prime := hp r (mem_insert_of_mem hr)
    have hc : Nat.Coprime l (∏ r ∈ P, r) := by
      apply Nat.Coprime.prod_right
      intro r hr
      exact (Nat.coprime_primes (hp l (mem_insert_self _ _)) (hp' r hr)).mpr
        (by rintro rfl; contradiction)
    rw [prod_insert hl]
    exact (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨h _ (mem_insert_self _ _),
      ih hp' (fun r hr => h r (mem_insert_of_mem hr))⟩

theorem wheel_count {P S : Finset ℕ} (hp : ∀ l ∈ P, Nat.Prime l)
    {a b p q : ℕ} (hs : ∀ n ∈ S, a ≤ n ∧ n < a+b*wheel6 P)
    (hr : ∀ n ∈ S, ∀ l ∈ P, n%l ∈ slots6 l p q) :
    S.card ≤ b * ∏ l ∈ P, free6 l p q := by
  let T := Fintype.piFinset fun l : P => slots6 l.val p q
  have he : T.card = ∏ l ∈ P, free6 l p q := by
    unfold T
    rw [Fintype.card_piFinset]
    calc
      _ = ∏ l : P, free6 l.val p q := prod_congr rfl fun l _ => slots_count (hp l l.property) _ _
      _ = _ := prod_attach P (fun l => free6 l p q)
  rw [← he,← card_range b,← card_product]
  have hw : 0 < wheel6 P := prod_pos fun l hl => (hp l hl).pos
  apply card_le_card_of_injOn (fun n => ((n-a)/wheel6 P, fun l : P => n%l.val))
  · intro n hn
    obtain ⟨hl,hu⟩ := hs n hn
    exact mem_product.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul hw).mpr (by
      omega)),Fintype.mem_piFinset.mpr (fun l => hr n hn l l.property)⟩
  · intro n hn m hm heq
    have hd : (n-a)/wheel6 P=(m-a)/wheel6 P := congrArg Prod.fst heq
    have hc : n ≡ m [MOD wheel6 P] := wheel_cong hp (fun l hl =>
      congrFun (congrArg Prod.snd heq) ⟨l,hl⟩)
    have hu : (n-a)%wheel6 P = (m-a)%wheel6 P :=
      Nat.ModEq.sub (hs n hn).1 (hs m hm).1 hc (Nat.ModEq.refl a)
    have he' := Nat.mod_add_div (n-a) (wheel6 P)
    rw [hd,hu,Nat.mod_add_div] at he'
    have := (hs n hn).1
    have := (hs m hm).1
    omega

end
end GN55
#print axioms GN55.slots_count
#print axioms GN55.wheel_count

