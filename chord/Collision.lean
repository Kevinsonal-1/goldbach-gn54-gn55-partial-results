import Mirror
set_option autoImplicit false
noncomputable section
namespace Chord
open Finset

def shifts (d n : ℕ) := (Icc 1 (n-6)).filter (fun h => 2*d ∣ h)
def quads (d n : ℕ) (G J : Finset ℕ) (h : ℕ) :=
  let B := bridgeRegion d (labels n) G J
  B.filter fun p => p+h ∈ B

lemma label_bounds {n p : ℕ} (h : p ∈ labels n) :
    3 ≤ p ∧ p ≤ n-3 ∧ p%2 = 1 ∧ p.Prime ∧ (n-p).Prime := by
  obtain ⟨hp,hq⟩ := mem_filter.mp h
  obtain ⟨hp1,hp2⟩ := mem_filter.mp hp
  obtain ⟨hq1,hq2⟩ := mem_filter.mp hq
  obtain ⟨hl,_⟩ := mem_Ico.mp hp1
  have := (mem_Ico.mp hq1).1
  exact ⟨hl,by omega,Nat.odd_iff.mp (hp2.odd_of_ne_two (by omega)),hp2,hq2⟩

lemma row_shift {d n p q : ℕ} (hp : p ∈ labels n) (hq : q ∈ labels n) (hle : p ≤ q) :
    L d p = L d q ↔ 2*d ∣ q-p := by
  have hp1 := (label_bounds hp).2.2.1
  have hq1 := (label_bounds hq).2.2.1
  rw [← Nat.modEq_iff_dvd' hle,Nat.ModEq,Nat.mod_mul,Nat.mod_mul (x := q) (a := 2)]
  unfold L
  omega

lemma pair_diagonal (G : Finset (ℕ × ℕ)) (C : Finset ℕ)
    (hd : ∀ p, (p,p) ∈ G ↔ p ∈ C)
    (hs : ∀ p q, (p,q) ∈ G ↔ (q,p) ∈ G) :
    G.card = C.card + 2*(G.filter fun z => z.1 < z.2).card := by
  have hswap : (G.filter fun z => z.1 < z.2).card = (G.filter fun z => z.2 < z.1).card := by
    refine card_bij' (fun z _ => z.swap) (fun z _ => z.swap) ?_ ?_ ?_ ?_
    · rintro ⟨p,q⟩ hp
      exact mem_filter.mpr ⟨(hs p q).mp (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩
    · rintro ⟨p,q⟩ hp
      exact mem_filter.mpr ⟨(hs p q).mp (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩
    · exact fun _ _ => rfl
    · exact fun _ _ => rfl
  have hdiag : ((G.filter fun z => ¬ z.1 < z.2).filter fun z => ¬ z.2 < z.1).card =
      C.card := by
    refine card_bij' (fun z _ => z.1) (fun p _ => (p,p)) ?_ ?_ ?_ ?_
    · rintro ⟨p,q⟩ hz
      obtain ⟨h1,h2⟩ := mem_filter.mp hz
      obtain ⟨hp,h3⟩ := mem_filter.mp h1
      have he : p = q := le_antisymm (not_lt.mp h2) (not_lt.mp h3)
      subst q
      exact (hd p).mp hp
    · intro p hp
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨(hd p).mpr hp,lt_irrefl p⟩,lt_irrefl p⟩
    · rintro ⟨p,q⟩ hz
      obtain ⟨h1,h2⟩ := mem_filter.mp hz
      exact Prod.ext rfl (le_antisymm (not_lt.mp h2) (not_lt.mp (mem_filter.mp h1).2))
    · exact fun _ _ => rfl
  have hh : ((G.filter fun z => ¬ z.1 < z.2).filter fun z => z.2 < z.1) =
      G.filter fun z => z.2 < z.1 := by
    ext z
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,not_lt.mpr h.2.le⟩,h.2⟩⟩
  have h1 := card_filter_add_card_filter_not (s := G) (fun z => z.1 < z.2)
  have h2 := card_filter_add_card_filter_not (s := G.filter fun z => ¬ z.1 < z.2)
    (fun z => z.2 < z.1)
  rw [hh,hdiag] at h2
  omega

theorem collision_exact (d n : ℕ) (G J : Finset ℕ) :
    (bridgePairs d (labels n) G J).card =
      (bridgeRegion d (labels n) G J).card + 2*∑ h ∈ shifts d n, (quads d n G J h).card := by
  let B := bridgeRegion d (labels n) G J
  let E := bridgePairs d (labels n) G J
  have he : ∀ p q, (p,q) ∈ E ↔ p ∈ B ∧ q ∈ B ∧ L d p = L d q := by
    intro p q
    simp only [E,B,bridgePairs,mem_filter,mem_product,and_assoc]
  have hd : ∀ p, (p,p) ∈ E ↔ p ∈ B := by intro p; simp [he]
  have hs : ∀ p q, (p,q) ∈ E ↔ (q,p) ∈ E := by
    intro p q
    rw [he,he,eq_comm (a := L d q)]
    tauto
  rw [pair_diagonal E B hd hs]
  let U := E.filter fun z => z.1 < z.2
  have hm : ∀ z ∈ U, z.2-z.1 ∈ shifts d n := by
    rintro ⟨p,q⟩ hz
    obtain ⟨hz',hlt⟩ := mem_filter.mp hz
    obtain ⟨hp,hq,hL⟩ := (he p q).mp hz'
    have hp' := (mem_filter.mp hp).1
    have hq' := (mem_filter.mp hq).1
    have hpl := (label_bounds hp').1
    have hqu := (label_bounds hq').2.1
    change p < q at hlt
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,(row_shift hp' hq' hlt.le).mp hL⟩
  have hf := sum_fiberwise_of_maps_to (s := U) (t := shifts d n)
    (g := fun z => z.2-z.1) hm (fun _ => (1:ℕ))
  simp only [sum_const,smul_eq_mul,mul_one] at hf
  have hcount : U.card = ∑ h ∈ shifts d n, (quads d n G J h).card := by
    rw [← hf]
    apply sum_congr rfl
    intro h hh
    obtain ⟨hh',hdvd⟩ := mem_filter.mp hh
    have hpos := (mem_Icc.mp hh').1
    refine card_bij' (fun z _ => z.1) (fun p _ => (p,p+h)) ?_ ?_ ?_ ?_
    · rintro ⟨p,q⟩ hz
      obtain ⟨hu,hsub⟩ := mem_filter.mp hz
      obtain ⟨hz',hlt⟩ := mem_filter.mp hu
      obtain ⟨hp,hq,_⟩ := (he p q).mp hz'
      change p < q at hlt
      change q-p = h at hsub
      have heq : p+h = q := by omega
      exact mem_filter.mpr ⟨hp,heq.symm ▸ hq⟩
    · intro p hp
      obtain ⟨hp',hq⟩ := mem_filter.mp hp
      have hr := (row_shift (d := d) (mem_filter.mp hp').1 (mem_filter.mp hq).1
        (Nat.le_add_right p h)).mpr (by simpa using hdvd)
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨(he p (p+h)).mpr ⟨hp',hq,hr⟩,
        Nat.lt_add_of_pos_right hpos⟩,Nat.add_sub_cancel_left p h⟩
    · rintro ⟨p,q⟩ hz
      have hlt : p < q := (mem_filter.mp (mem_filter.mp hz).1).2
      have hsub : q-p = h := (mem_filter.mp hz).2
      exact Prod.ext rfl (show p+h=q by omega)
    · exact fun _ _ => rfl
  rw [hcount]
#print axioms collision_exact


lemma quad_factors {d n p h : ℕ} {G J : Finset ℕ}
    (hp : p ∈ quads d n G J h) :
    3 ≤ p ∧ p+h ≤ n-3 ∧ p.Prime ∧ (p+h).Prime ∧ (n-p).Prime ∧ (n-(p+h)).Prime := by
  obtain ⟨ha,hb⟩ := mem_filter.mp hp
  obtain ⟨h1,_,_,h2,h3⟩ := label_bounds (mem_filter.mp ha).1
  obtain ⟨_,h4,_,h5,h6⟩ := label_bounds (mem_filter.mp hb).1
  exact ⟨h1,h4,h2,h5,h3,h6⟩

theorem deficit_subset (d : ℕ) (G D : Finset ℕ) (f : ℕ → ℕ) (hs : D ⊆ G)
    (hb : ∀ a ∈ D, f a ≤ d/2) :
    let N : ℝ := G.card
    let k : ℝ := D.card
    let B : ℝ := ∑ a ∈ G, (f a:ℝ)
    let E : ℝ := ∑ a ∈ G, (f a:ℝ)^2
    N * budget d < B →
    k*(B - N*budget d)^2 ≤ (N-k)*(N*E-B^2) := by
  intro N k B E hm
  have hk : 0 ≤ k := by unfold k; positivity
  have hn : 0 ≤ N := by unfold N; positivity
  rcases hk.eq_or_lt with he|he
  · rw [← he,zero_mul,sub_zero]
    apply mul_nonneg hn
    have hm1 := sum_mul_sq_le_sq_mul_sq G (fun _ => (1:ℝ)) (fun a => (f a:ℝ))
    simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hm1
    exact sub_nonneg.mpr hm1
  have hn' : 0 < N := he.trans_le (Nat.cast_le.mpr (card_le_card hs))
  have hcs := centered_cs G (fun a => (f a:ℝ)) (fun a => if a ∈ D then (1:ℝ) else 0) hn'
  have hi : G.filter (fun a => a ∈ D) = D := by rw [filter_mem_eq_inter,inter_eq_right.mpr hs]
  simp only [mul_ite,mul_one,mul_zero,ite_pow,one_pow,zero_pow (by decide : 2 ≠ 0),
    ← sum_filter,hi,sum_const,nsmul_eq_mul] at hcs
  let s := ∑ a ∈ D, (f a:ℝ)
  change (N*s-B*k)^2 ≤ (N*E-B^2)*(N*k-k^2) at hcs
  have hle : s ≤ k*budget d := by
    calc
      _ ≤ ∑ _a ∈ D, budget d := by
        apply sum_le_sum
        intro a ha
        exact Nat.cast_le.mpr (hb a ha)
      _ = _ := by rw [sum_const,nsmul_eq_mul]
  have hl : k*(B-N*budget d) ≤ B*k-N*s := by
    linarith only [mul_le_mul_of_nonneg_left hle hn]
  have hsq := pow_le_pow_left₀ (mul_nonneg hk (sub_nonneg.mpr hm.le)) hl 2
  apply le_of_mul_le_mul_left _ he
  linarith only [hsq,hcs]

theorem bad_rows_exact (d n : ℕ) (G D J : Finset ℕ) (hs : D ⊆ G)
    (hb : ∀ a ∈ D, (toCols d (labels n) J a).card ≤ d/2) :
    let N : ℝ := G.card
    let k : ℝ := D.card
    let B : ℝ := (bridgeRegion d (labels n) G J).card
    let Q : ℝ := ∑ h ∈ shifts d n, ((quads d n G J h).card : ℝ)
    N * budget d < B →
    k*(B - N*budget d)^2 ≤ (N-k)*(N*(B+2*Q)-B^2) := by
  intro N k B Q
  let f := fun a => (toCols d (labels n) J a).card
  have h1 : ∑ a ∈ G, (f a : ℝ) = B := by
    unfold f B
    exact_mod_cast bridge_first d (labels n) G J
  have h2 : ∑ a ∈ G, (f a : ℝ)^2 = B+2*Q := by
    have hh := (bridge_second d (labels n) G J).trans (collision_exact d n G J)
    unfold f B Q
    exact_mod_cast hh
  have hh := deficit_subset d G D f hs hb
  dsimp only at hh
  rw [h1,h2] at hh
  exact hh
#print axioms bad_rows_exact


theorem cap_deficit (G D : Finset ℕ) (f : ℕ → ℕ) (U b : ℝ)
    (hs : D ⊆ G) (hf : ∀ a ∈ G, (f a:ℝ) ≤ U)
    (hb : ∀ a ∈ D, (f a:ℝ) ≤ b) :
    (D.card:ℝ)*(U-b) ≤ (G.card:ℝ)*U - ∑ a ∈ G, (f a:ℝ) := by
  calc
    _ = ∑ _a ∈ D, (U-b) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ a ∈ D, (U-(f a:ℝ)) := sum_le_sum fun a ha => sub_le_sub_left (hb a ha) _
    _ ≤ ∑ a ∈ G, (U-(f a:ℝ)) := sum_le_sum_of_subset_of_nonneg hs
      (fun a ha _ => sub_nonneg.mpr (hf a ha))
    _ = _ := by rw [sum_sub_distrib,sum_const,nsmul_eq_mul]

theorem cap_collision (d n : ℕ) (G J : Finset ℕ) (U : ℝ)
    (hu : ∀ a ∈ G, ((toCols d (labels n) J a).card:ℝ) ≤ U) :
    let B : ℝ := (bridgeRegion d (labels n) G J).card
    let Q : ℝ := ∑ h ∈ shifts d n, ((quads d n G J h).card : ℝ)
    B+2*Q ≤ U*B := by
  intro B Q
  let f := fun a => (toCols d (labels n) J a).card
  have h1 : ∑ a ∈ G, (f a : ℝ) = B := by
    unfold f B
    exact_mod_cast bridge_first d (labels n) G J
  have h2 : ∑ a ∈ G, (f a : ℝ)^2 = B+2*Q := by
    have hh := (bridge_second d (labels n) G J).trans (collision_exact d n G J)
    unfold f B Q
    exact_mod_cast hh
  rw [← h2,← h1,mul_sum]
  apply sum_le_sum
  intro a ha
  rw [sq]
  exact mul_le_mul_of_nonneg_right (hu a ha) (by positivity)

/-- In addition to the original even number, both neighbouring even sums
give valid odd-prime labels. This remains true at p=3 and p+h=n-3. -/
lemma quad_neighbours {d n p h : ℕ} {G J : Finset ℕ} (hp : p ∈ quads d n G J h) :
    p ∈ labels (n-h) ∧ p+h ∈ labels (n+h) := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := quad_factors hp
  have hn : 6 ≤ n := by omega
  simp only [labels,primes,mem_filter,mem_Ico]
  rw [show n-h-p = n-(p+h) by omega,show n+h-(p+h) = n-p by omega]
  exact ⟨⟨⟨⟨h1,by omega⟩,h3⟩,⟨⟨by omega,by omega⟩,h6⟩⟩,
    ⟨⟨⟨by omega,by omega⟩,h4⟩,⟨⟨by omega,by omega⟩,h5⟩⟩⟩
#print axioms cap_collision
#print axioms quad_neighbours
end Chord

