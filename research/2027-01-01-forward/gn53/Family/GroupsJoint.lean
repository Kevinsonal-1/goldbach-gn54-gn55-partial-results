import PickJoint
import Point11
/- Generalizes Fresh.pack (Many11) to a variable number of columns, with one
   shared layer and wheel class across all groups. -/
namespace GN53.Slots.Joint
open Finset Packets Packets.Chen Filter
open scoped Classical
set_option maxHeartbeats 1800000

def Across (n m d : ℕ) (p : ℕ → ℕ → ℕ) :=
  ∀ i < m, ∀ j < m, i < j → ∀ a < d, ∀ b < d, Nat.Coprime (n-p i a) (n-p j b)

theorem batches {k n d v : ℕ} {Q : Finset ℕ}
    (hk : 2200 ≤ k) (hn : 2^k ≤ n) (hu : n < 2*2^k)
    (hl : 2 ≤ d) (hd : d ≤ k) (hs : slots k ≤ d)
    (hq : Q ⊆ keep k n) (hv : ∀ x∈Q, x % modulus k = v)
    (hh : 4*(3^d-1) < Q.card) (m : ℕ) (hm : m≤rows k) :
    ∃ p : ℕ → ℕ → ℕ, (∀ i < m, ∀ j < d, p i j∈Q) ∧
      (∀ i < m, Fresh.Mutual (p i) d n ∧ Universal k d (p i)) ∧ Across n m d p := by
  induction m with
  | zero =>
    exact ⟨fun _ _ => 0,fun i hi => by omega,fun i hi => by omega,fun i hi => by omega⟩
  | succ m ih =>
    obtain ⟨p,hp,hg,ha⟩ := ih (by omega)
    obtain ⟨u,hu,hmu,hgap,hcop⟩ := pick hk hn hu hl hd hs hq hv hh (by omega : m≤rows k) hp
    refine ⟨Function.update p m u,?_,?_,?_⟩
    · intro i hi
      by_cases e : i=m
      · simpa [e] using hu
      rw [Function.update_of_ne e]
      exact hp _ (by omega)
    · intro i hi
      by_cases e : i=m
      · rw [e,Function.update_self]
        exact ⟨hmu,hgap⟩
      rw [Function.update_of_ne e]
      exact hg _ (by omega)
    intro i hi j hj hij
    rw [Function.update_of_ne (show i≠m by omega)]
    by_cases e : j=m
    · rw [e,Function.update_self]
      exact hcop i (by omega)
    rw [Function.update_of_ne e]
    exact ha _ (by omega) _ (by omega) hij

def Entry (k n j v x : ℕ) (B : Finset ℕ) : Prop :=
  x∈B ∧ 5≤x ∧ x<2^k/2 ∧ 4*len k < x ∧ x ≤ 5*len k ∧ x.Prime ∧
  x % modulus k = v ∧ 1 < n-x ∧ Squarefree (n-x) ∧
  (∀ r ∈ fac n x, n ≤ r^8) ∧ (fac n x).length = j ∧
  (j=1 → (n-x).Prime) ∧ (j=2 → Fresh.Split n x)

def Family (k n : ℕ) (B : Finset ℕ) : Prop :=
  ∃ j ∈ Icc 1 2, ∃ v ∈ admiss n (modulus k), ∃ p : ℕ → ℕ → ℕ,
    (∀ i < rows k, ∀ l < count k, Entry k n j v (p i l) B) ∧
    (∀ i < rows k, Fresh.Mutual (p i) (count k) n ∧ Universal k (count k) (p i)) ∧
    Across n (rows k) (count k) p

theorem robust :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, 2^k ≤ n → n < 2*2^k → Even n →
      ∀ B ⊆ keep k n, (keep k n).card ≤ 2*B.card → Family k n B := by
  filter_upwards [balanced_mass,high_enough 48000,eventually_ge_atTop (2200:ℕ),two_population]
    with k hb hh hk hpop n hn hu he B hB hhalf
  obtain ⟨hp,hb⟩ := hb n hn hu he
  have hc : 0 < (keep k n).card := by
    have h := hpop n hn hu he
    have hd := (sizes hk).1
    by_contra! hx
    rw [show (keep k n).card=0 by omega,mul_zero] at h
    omega
  obtain ⟨hl,hd,hbig⟩ := budget hk hh hc hb
  obtain ⟨j,hj,v,hv,Q,hQ,hq,hr⟩ := pool hk hp hbig hB hhalf
  obtain ⟨p,hp',hg,ha⟩ := batches hk hn hu hl hd (Nat.le_add_right _ _) (hQ.trans hB)
    (fun x hx => (hr x hx).2) hq _ le_rfl
  refine ⟨j,hj,v,hv,p,?_,hg,ha⟩
  have hband : InBand k Q := by
    intro x hx
    obtain ⟨hl',hu',_⟩ := Fresh.keeps hn (hB (hQ hx))
    exact ⟨hl',by omega⟩
  intro i hi l hle
  have hx := hp' i hi l hle
  have hx' := hB (hQ hx)
  obtain ⟨hl',hu'⟩ := bounds hk hband hx
  obtain ⟨hs,hpr,hgt,hnd,hw⟩ := mem_filter.mp (mem_filter.mp hx').1
  obtain ⟨hlo,hup⟩ := mem_Ioc.mp hs
  obtain ⟨hj',hv'⟩ := hr _ hx
  exact ⟨hQ hx,hl',hu',hlo,hup,hpr,hv',hgt,
    (Nat.squarefree_iff_nodup_primeFactorsList (by omega)).mpr hnd,hw,hj',
    fun h => (Packets.exact_one hgt).mp (hj'.trans h),
    fun h => Fresh.shape hx' (hj'.trans h)⟩

#print axioms batches
#print axioms robust
end GN53.Slots.Joint

