import Targets
/- The common physical anchor uses the multiscale idea of Tian Xia, Lemma 2.1
   (DOI 10.5281/zenodo.25387349), as relayed in this project. Cell diameter
   and bad-fibre counting adapted from GN53.Slots.Anchor. -/
namespace GN53.General
open Finset
noncomputable section
set_option maxHeartbeats 1200000

def cell (X m x : ℕ) := (x-X)*m/(X+1)
lemma cell_bound {X m x : ℕ} (hm : 0 < m) (hx : x ≤ 2*X) : cell X m x < m := by
  apply (Nat.div_lt_iff_lt_mul (Nat.succ_pos X)).mpr
  rw [mul_comm m]
  exact Nat.mul_lt_mul_of_pos_right (by omega) hm

lemma diameter {X m x y : ℕ} (hm : 0 < m) (hx : X ≤ x) (hy : X ≤ y)
    (h : cell X m x = cell X m y) : |(x:ℤ)-y| ≤ ((X/m:ℕ):ℤ) := by
  have aux (u v : ℕ) (hu : X ≤ u) (hv : X ≤ v) (he : cell X m u = cell X m v) :
      u-v ≤ X/m := by
    have hu' : (u-X)*m < (X+1)*(cell X m u + 1) := Nat.lt_mul_div_succ _ (Nat.succ_pos _)
    have hv' : (X+1)*cell X m v ≤ (v-X)*m := Nat.mul_div_le _ _
    rw [he,Nat.sub_mul,mul_add,mul_one] at hu'
    rw [Nat.sub_mul] at hv'
    have hh := Nat.mul_le_mul_right m hu
    have hh' := Nat.mul_le_mul_right m hv
    rw [Nat.le_div_iff_mul_le hm,Nat.sub_mul]
    omega
  have := aux x y hx hy h
  have := aux y x hy hx h.symm
  rw [abs_le]
  omega

def fibre (Q : Finset ℕ) (X m a : ℕ) :=
  Q.filter fun x => cell X m x = cell X m a

def bad (Q : Finset ℕ) (X m t : ℕ) :=
  Q.filter fun a => (fibre Q X m a).card ≤ t

lemma few {Q : Finset ℕ} {X m : ℕ} (hm : 0 < m) (hq : ∀ x ∈ Q, x ≤ 2*X) (t : ℕ) :
    (bad Q X m t).card ≤ m*t := by
  have hf : Set.MapsTo (cell X m) (bad Q X m t : Set ℕ) (range m : Set ℕ) :=
    fun x hx => mem_range.mpr (cell_bound hm (hq _ (mem_filter.mp hx).1))
  rw [card_eq_sum_card_fiberwise hf]
  refine (sum_le_sum (g:=fun _ => t) ?_).trans (by simp)
  intro i _
  let A := (bad Q X m t).filter fun x => cell X m x = i
  change A.card ≤ t
  by_cases ha : A.Nonempty
  · obtain ⟨a,ha⟩ := ha
    obtain ⟨ha,hai⟩ := mem_filter.mp ha
    apply le_trans _ (mem_filter.mp ha).2
    apply card_le_card
    intro y hy
    obtain ⟨hy,hyi⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨(mem_filter.mp hy).1,hyi.trans hai.symm⟩
  · simp [not_nonempty_iff_eq_empty.mp ha]

lemma allocate {Q d : ℕ} {f : ℕ → ℕ} (hq : 0 < Q)
    (hf : ∀ i < d, f i * H i ≤ Q) : ∑ i ∈ range d, f i < Q := by
  have ht := mul_lt_mul_of_pos_left (telescope d) (show (0:ℝ)<Q by positivity)
  rw [mul_one,mul_sum] at ht
  suffices (∑ i ∈ range d, (f i:ℝ)) < Q by exact_mod_cast this
  refine lt_of_le_of_lt (sum_le_sum ?_) ht
  intro i hi
  rw [← mul_div_assoc,mul_one]
  exact (le_div_iff₀ (by exact_mod_cast Hpos i)).mpr (by exact_mod_cast hf i (mem_range.mp hi))

def cells (B i : ℕ) := 2*B*H i
lemma cells_pos {B : ℕ} (hB : 0 < B) (i : ℕ) : 0 < cells B i :=
  Nat.mul_pos (by omega) (Hpos i)

theorem anchor {B X : ℕ} {Q : Finset ℕ} (hB : 0 < B) (hx : 0 < X)
    (hq : 0 < Q.card) (hQ : ∀ x ∈ Q, X ≤ x ∧ x ≤ 2*X) (d : ℕ) :
    ∃ a ∈ Q, (2*B)*(∑ i ∈ range d, X / cells B i) < X ∧
      ∀ i < d, Q.card < (fibre Q X (cells B i) a).card * (2*B*H i^2) := by
  let t := fun i => Q.card / (2*B*H i^2)
  let F := fun i => bad Q X (cells B i) (t i)
  have hb : ((range d).biUnion F).card < Q.card := by
    refine lt_of_le_of_lt card_biUnion_le (allocate hq ?_)
    intro i _
    apply (Nat.mul_le_mul_right _ (few (cells_pos hB i) (fun x h => (hQ x h).2) (t i))).trans
    rw [show cells B i * t i * H i = t i * (2*B*H i^2) by unfold cells; ring]
    exact Nat.div_mul_le_self _ _
  obtain ⟨a,ha,he⟩ := exists_mem_notMem_of_card_lt_card hb
  refine ⟨a,ha,?_,?_⟩
  · rw [mul_sum]
    refine allocate hx fun i _ => ?_
    rw [show 2*B*(X / cells B i)*H i = X / cells B i * cells B i by unfold cells; ring]
    exact Nat.div_mul_le_self _ _
  · intro i hi
    have hh : t i < (fibre Q X (cells B i) a).card := by
      by_contra! hn
      exact he (mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem_filter.mpr ⟨ha,hn⟩⟩)
    have := Hpos i
    exact (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2*B*H i^2)).mp hh

#print axioms anchor
end
end GN53.General
