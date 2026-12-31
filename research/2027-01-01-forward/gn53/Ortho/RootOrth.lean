import Admissible
/- General finite root sets. CRT uniqueness and the cardinality argument
   are adapted from GN53.Slots.admiss_card. -/
namespace GN53.Slots.Energy
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

abbrev Roots := ℕ → Finset ℕ
def valid (B : Roots) (p : ℕ) := p.Prime ∧ B p ⊆ range p ∧ 2*(B p).card ≤ p
def wt (B : Roots) (p : ℕ) : ℝ := (B p).card / ((p:ℝ) - (B p).card)
def localF (B : Roots) (p r : ℕ) : ℝ := if r ∈ B p then -1 else wt B p
def term (B : Roots) (S : Finset ℕ) (x : ℕ) := ∏ p ∈ S, localF B p (x%p)
def weight (B : Roots) (S : Finset ℕ) := ∏ p ∈ S, wt B p
def period (S : Finset ℕ) := ∏ p ∈ S, p

variable {B : Roots} {S T : Finset ℕ} {p : ℕ}

lemma wt_bounds (h : valid B p) : 0 ≤ wt B p ∧ wt B p ≤ 1 := by
  obtain ⟨hp,_,hh⟩ := h
  have hpos := hp.pos
  have hd : 0 < (p:ℝ) - (B p).card := sub_pos.mpr (by exact_mod_cast
    (show (B p).card < p by omega))
  unfold wt
  exact ⟨by positivity,(div_le_one hd).mpr (by
    have : (2:ℝ)*(B p).card ≤ p := by exact_mod_cast hh
    linarith)⟩

lemma local_sums (h : valid B p) :
    (∑ r ∈ range p, localF B p r) = 0 ∧
    (∑ r ∈ range p, localF B p r * localF B p r) = p * wt B p := by
  obtain ⟨hp,hb,hh⟩ := h
  have hpos := hp.pos
  have hd : 0 < (p:ℝ) - (B p).card := sub_pos.mpr (by exact_mod_cast
    (show (B p).card < p by omega))
  have he : (range p).filter (· ∈ B p) = B p := by
    ext i
    exact mem_filter.trans ⟨And.right,fun hi => ⟨hb hi,hi⟩⟩
  have hx (f : ℝ → ℝ) :
      (∑ r ∈ range p, f (localF B p r)) =
        p * f (wt B p) + (B p).card * (f (-1) - f (wt B p)) := by
    simp_rw [show ∀ r, f (localF B p r) = f (wt B p) +
      if r ∈ B p then f (-1)-f (wt B p) else 0 from fun r => by
        unfold localF; split <;> ring]
    rw [sum_add_distrib,←sum_filter,he,sum_const,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul]
  refine ⟨(hx (fun i => i)).trans ?_,(hx (fun i => i*i)).trans ?_⟩ <;>
    unfold wt <;> field_simp <;> ring

lemma crt_sum (S : Finset ℕ) (hp : ∀ p∈S, Nat.Prime p) (f : ℕ → ℕ → ℝ) :
    (∑ x ∈ range (period S), ∏ p ∈ S, f p (x%p)) =
      ∏ p ∈ S, ∑ r ∈ range p, f p r := by
  let φ : ℕ → (∀ _p ∈ S, ℕ) := fun x p _ => x%p
  have hf : Set.MapsTo φ (range (period S) : Set ℕ) (S.pi range : Set _) :=
    fun _ _ => mem_pi.mpr (fun p h => mem_range.mpr (Nat.mod_lt _ (hp p h).pos))
  have hi : Set.InjOn φ (range (period S) : Set ℕ) := by
    intro x hx y hy he
    exact (crt_unique S hp (fun p h => congrFun (congrFun he p) h)).eq_of_lt_of_lt
      (mem_range.mp hx) (mem_range.mp hy)
  have hc : (S.pi range).card ≤ (range (period S)).card := by
    simp [card_pi,period]
  have ho := surjOn_of_injOn_of_card_le φ hf hi hc
  rw [Finset.prod_sum]
  refine sum_bij (fun x _ => φ x) (fun _ hx => hf hx)
    (fun _ hx _ hy he => hi hx hy he) (fun _ hy => ?_) (fun x _ => ?_)
  · obtain ⟨x,hx,hxy⟩ := ho hy
    exact ⟨x,hx,hxy⟩
  · exact (prod_attach S (fun p => f p (x%p))).symm

def paired (B : Roots) (S T : Finset ℕ) (p r : ℕ) :=
  (if p ∈ S then localF B p r else 1)*(if p ∈ T then localF B p r else 1)

lemma expand_pair (B : Roots) (S T : Finset ℕ) (x : ℕ) :
    term B S x * term B T x = ∏ p ∈ S ∪ T, paired B S T p (x%p) := by
  unfold paired term
  rw [prod_mul_distrib,←prod_filter,←prod_filter]
  simp only [show (S ∪ T).filter (· ∈ S) = S by ext; simp,
    show (S ∪ T).filter (· ∈ T) = T by ext; simp]

theorem orthogonal (hs : ∀ p∈S ∪ T, valid B p) :
    (∑ x ∈ range (period (S ∪ T)), term B S x * term B T x) =
      if S = T then (period (S ∪ T):ℝ)*weight B S else 0 := by
  simp_rw [expand_pair]
  rw [crt_sum _ (fun p h => (hs p h).1)]
  split
  · rename_i he
    subst T
    rw [union_idempotent]
    unfold period weight
    rw [Nat.cast_prod,←prod_mul_distrib]
    refine prod_congr rfl fun p hp => ?_
    simpa [paired,hp] using (local_sums (hs p (mem_union_left _ hp))).2
  · rename_i he
    have hdiff : ∃ p, ¬(p ∈ S ↔ p ∈ T) := by
      by_contra! h
      exact he (Finset.ext h)
    obtain ⟨p,hp⟩ := hdiff
    have hm : p ∈ S ∪ T := mem_union.mpr (by tauto)
    refine prod_eq_zero hm ?_
    have hh := (local_sums (hs p hm)).1
    by_cases h : p ∈ S
    · have hn : p ∉ T := by tauto
      simpa [paired,h,hn] using hh
    have hn : p ∈ T := by tauto
    simpa [paired,h,hn] using hh

#print axioms crt_sum
#print axioms orthogonal
end
end GN53.Slots.Energy
