import ReserveJoint
/- Adapted from the arbitrary-subset method of Fresh.share and Fresh.avoid
   (Reserve11). Here Q can occupy the full interval; its local replacement
   sets are recalculated after excluding each earlier batch. -/
namespace GN53.Slots.Joint
open Finset Packets Packets.Chen
open scoped Classical
set_option maxHeartbeats 1800000
variable {k n m d : ℕ} {Q : Finset ℕ}

lemma cost (hn : 2^k ≤ n) (hz : 4*k<2^(k/9)) (hk : 2200≤k)
    (hq : Q ⊆ keep k n) {x : ℕ} (hx : x ∈ Q) :
    (Q.filter fun u => ¬ Nat.Coprime (n-x) (n-u)).card * 2^(k/9) ≤ 3*n := by
  have ha (u : ℕ) (hu : u∈Q) := (Fresh.keeps hn (hq hu)).2.2.2
  have hh := Fresh.blocked (by omega : 3≤2^(k/9)) ha (q:=1)
    (by unfold Fresh.Same;intro u _ v _;omega) hx ⟨0,rfl⟩
  let S := (Q.erase x).filter fun u => ¬Nat.Coprime (n-x) (n-u)
  have hs : (Q.filter fun u => ¬Nat.Coprime (n-x) (n-u)) ⊆ insert x S := by
    intro u hu
    obtain ⟨hm,hne⟩ := mem_filter.mp hu
    by_cases he : u=x
    · exact mem_insert.mpr (Or.inl he)
    exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_erase.mpr ⟨he,hm⟩,hne⟩))
  have hc := (card_le_card hs).trans (card_insert_le _ _)
  refine (Nat.mul_le_mul_right _ hc).trans ?_
  rw [one_mul] at hh
  have he : 2^(k/9)≤n := (Nat.pow_le_pow_right (by decide) (Nat.div_le_self k 9)).trans hn
  unfold S
  linarith only [hh,he]

theorem pick {p : ℕ → ℕ → ℕ} {v : ℕ}
    (hk : 2200 ≤ k) (hn : 2^k ≤ n) (hu : n < 2*2^k)
    (hl : 2 ≤ d) (hd : d ≤ k) (hs : slots k ≤ d)
    (hq : Q ⊆ keep k n) (hv : ∀ x∈Q, x % modulus k = v)
    (hh : 4*(3^d-1) < Q.card) (hm : m≤rows k)
    (hp : ∀ i < m, ∀ j<d, p i j∈Q) :
    ∃ u : ℕ → ℕ, (∀ j<d, u j∈Q) ∧ Fresh.Mutual u d n ∧ Universal k d u ∧
      ∀ i < m, ∀ j<d, ∀ l<d, Nat.Coprime (n-p i j) (n-u l) := by
  let J := (range m) ×ˢ (range d)
  let S := fun a : ℕ×ℕ => Q.filter fun y => ¬Nat.Coprime (n-p a.1 a.2) (n-y)
  let F := J.biUnion S
  obtain ⟨hz,hr⟩ := reserve hk hu
  have hc : F.card * 2^(k/9) ≤ m*d*(3*n) := by
    refine (Nat.mul_le_mul_right _ (show F.card ≤ ∑ a∈J,(S a).card from card_biUnion_le)).trans ?_
    rw [sum_mul]
    refine (sum_le_sum (g:=fun _ => 3*n) ?_).trans_eq (by simp [J])
    intro a ha
    obtain ⟨hi,hj⟩ := mem_product.mp ha
    exact cost hn hz hk hq (hp _ (mem_range.mp hi) _ (mem_range.mp hj))
  have h1 : 1 ≤ rows k := by unfold rows; exact Nat.succ_le_of_lt (by positivity)
  have hf : F.card < 3^d := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (2^(k/9)))
    have hmk := Nat.mul_le_mul hm (hd.trans (Nat.le_self_pow (by decide : (3:ℕ)≠0) k))
    refine lt_of_le_of_lt hc (lt_of_le_of_lt ?_ (hr.trans_le
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hs))))
    linarith only [Nat.mul_le_mul_right n hmk,Nat.zero_le (rows k * k^3*n)]
  have hw : waste k n (2^(k/9)) < 3^d := by
    unfold waste
    apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    exact lt_of_le_of_lt (Nat.mul_le_mul_right n (Nat.le_mul_of_pos_right _ h1))
      (hr.trans_le (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hs)))
  have hc' : 3^d + waste k n (2^(k/9)) ≤ (Q \ F).card := by
    have ht : Q ⊆ (Q \ F) ∪ F := fun a ha => by
      by_cases h : a∈F
      · exact mem_union_right _ h
      exact mem_union_left _ (mem_sdiff.mpr ⟨ha,h⟩)
    have hh' := (card_le_card ht).trans (card_union_le _ _)
    have : 3^2 ≤ 3^d := Nat.pow_le_pow_right (by decide) hl
    omega
  have hb : InBand k (Q \ F) := by
    intro x hx
    obtain ⟨hx,hy,_⟩ := Fresh.keeps hn (hq (mem_sdiff.mp hx).1)
    exact ⟨hx,by omega⟩
  obtain ⟨a,ha,u,hu',hmut,hsum,haff⟩ := clean_cluster hk hu hz (by omega : 1≤d) hd hb
    (fun _ hx => (Fresh.keeps hn (hq (mem_sdiff.mp hx).1)).2.2.2) hc'
  have huq (j : ℕ) (hj : j<d) := (mem_sdiff.mp (hu' j hj)).1
  refine ⟨u,huq,hmut,wide_gap (sparse_units hk).1.le hk hd (hb _ ha).1
    (fun i hi => (hb _ (hu' i hi)).2)
    (fun i hi => (hv _ (huq i hi)).trans (hv _ (mem_sdiff.mp ha).1).symm) hsum haff,?_⟩
  intro i hi j hj l hle
  by_contra hno
  exact (mem_sdiff.mp (hu' _ hle)).2 (mem_biUnion.mpr ⟨(i,j),mem_product.mpr ⟨mem_range.mpr hi,
    mem_range.mpr hj⟩,mem_filter.mpr ⟨huq _ hle,hno⟩⟩)

#print axioms cost
#print axioms pick
end GN53.Slots.Joint

