import Poly14
namespace GN53.Narrow
open Real Finset Filter GN53.Packets GN53.Packets.Chen GN53.Packets.Slice GN53.Packets.Slice.Front GN53.ChenGrid
open Barycenter.BV
open Barycenter.BV.Dynamic.Cut (depth)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
variable {k n z a b i : ℕ}

def smallB (n : ℕ) := (marked n).filter fun b => b^4<n
def weight (n b : ℕ) := 10001/10000*(log b/log n)
def cost (k n b : ℕ) := weight n b*(rate (X k n) b*(3624/1000/depth (sized n 8) b))

lemma in_grid (hn : 0<log n) (hb : b∈smallB n) : levelBin n b ∈ Ico 3072 6144 := by
  obtain ⟨h,ht⟩ := mem_filter.mp hb
  obtain ⟨_,hp,hb',_⟩ := mem_filter.mp (mem_filter.mp h).1
  have hl := (bands hn hp.pos).1
  have hh := hp.pos
  have hu := log_lt_log (by positivity : (0:ℝ)<(b:ℝ)^4)
    (by exact_mod_cast ht : (b:ℝ)^4<n)
  rw [log_pow,Nat.cast_ofNat] at hu
  unfold stepLog at hl
  refine mem_Ico.mpr ⟨Sweep.lower_index hn hp.pos hb',?_⟩
  by_contra! hh
  have hi : (6144:ℝ)≤levelBin n b := by exact_mod_cast hh
  linarith only [hu,hl,mul_le_mul_of_nonneg_right hi hn.le]

lemma weight_range (hn : 0<log n) (hb : b∈smallB n) :
    0≤weight n b ∧ weight n b≤1 := by
  obtain ⟨h,ht⟩ := mem_filter.mp hb
  have hp := (mem_filter.mp (mem_filter.mp h).1).2.1
  have h₁ := log_nonneg (by exact_mod_cast hp.one_lt.le : (1:ℝ)≤b)
  have hh := hp.pos
  have hu := log_lt_log (by positivity : (0:ℝ)<(b:ℝ)^4)
    (by exact_mod_cast ht : (b:ℝ)^4<n)
  rw [log_pow,Nat.cast_ofNat] at hu
  unfold weight
  refine ⟨by positivity,?_⟩
  rw [←mul_div_assoc,div_le_iff₀ hn]
  linarith

lemma cost_term (hn : 0<log n) (hb : b∈smallB n) (he : levelBin n b=i)
    (hr : rate (X k n) b ≤ 100001/100000*(1/(b:ℝ))) :
    cost k n b ≤ (10001/10000*((i:ℝ)+1)/24576*(100001/100000)*(3624/1000)*poly i)*(1/(b:ℝ)) := by
  have hi := (mem_Ico.mp (in_grid hn hb)).2
  rw [he] at hi
  have hp := (mem_filter.mp (mem_filter.mp (mem_filter.mp hb).1).1).2.1
  have h := (bands hn hp.pos).2
  rw [he,stepLog] at h
  have hl : 3948/1000-((i:ℝ)+1)/3072 ≤ depth (sized n 8) b := by
    unfold depth Barycenter.BV.Dynamic.Cut.D
    rw [sized_log]
    exact sub_le_sub_left ((div_le_iff₀ (by positivity : 0<log n/8)).mpr (by linarith)) _
  obtain ⟨h₁,h₂⟩ := quad hi hl
  have hs : 0≤poly i := (by positivity : 0≤1/depth (sized n 8) b).trans h₁
  have hw : weight n b ≤ 10001/10000*((i:ℝ)+1)/24576 := by
    unfold weight
    rw [←mul_div_assoc,div_le_iff₀ hn]
    linarith
  unfold cost
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hr (by positivity : 0≤3624/1000/depth (sized n 8) b))
    (weight_range hn hb).1).trans ?_
  rw [show 3624/1000/depth (sized n 8) b=3624/1000*(1/depth (sized n 8) b) by ring]
  refine (mul_le_mul hw (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ)≤3624/1000))
    (by positivity : 0≤100001/100000*(1/(b:ℝ)))) (by positivity) (by positivity)).trans_eq ?_
  ring

#print axioms in_grid
#print axioms cost_term
end
end GN53.Narrow
