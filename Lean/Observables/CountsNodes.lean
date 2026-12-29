import CountsCross

/-!
# Truncate the crossed reading at the low band with a uniform error
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Counts
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked
open Slab.AlongTime
open Slab.AlongTime.Lattice (density_bounds)
open Stress (TwoStep leafLog bareList bare_valid unitWeight normalize_sum)
variable {β ε α B C L R η μ z M : ℝ} {k : ℤ} {l d : ℕ}
variable {n j m t s x y a b c i r h K : ℕ}
variable {X D Y : ℕ → ℝ} {P : Period → ℝ} {q : Mesh 1}
variable {G : ℕ → ℕ → ℝ}
variable (V : Cuts)

def nodes (t r m : ℕ) (i : Fin r) := if m = 0 then 0 else node V t m i

lemma nodes_ok (p : 2 ≤ t) (r m : ℕ) (i : Fin r) :
    nodes V t r m i ∈ Set.Icc (0:ℝ) 1 := by
  unfold nodes
  split
  · exact ⟨le_rfl,zero_le_one⟩
  next h => exact node_range V p (by omega) _

lemma dominated (p : 2 ≤ t) (k : 0 < m) (i : ℕ) :
    node V t m i ≤ unitWeight (V.D (m*t)) i :=
  div_le_div_of_nonneg_left ((V.col _).1 _) (V.col _).top (top V p k)

lemma crossed (p : 2 ≤ t) (k : 0 < m) (l : t ≤ s) :
    val V t s m ≤ mass (weights (V.D (m*t)) t) := by
  have d := valid (V.col (m*t)) p
  apply hasSum_le _ (series V _ _ (p.trans l)) d.sum.hasSum
  intro i
  have u := node_range V p k i
  exact (pow_le_pow_of_le_one u.1 u.2 l).trans
    (pow_le_pow_left₀ u.1 (dominated V p k i) _)

theorem truncate (p : 2 ≤ t) (k : 0 < m) (s₀ : (r+1)*t ≤ s) (e : ε ≤ 1)
    (h : u (weights (V.D (m*t)) t) (r+1) ≤ ε) :
    |val V t s m| ≤ degree r ∧ |∑ i, nodes V t r m i ^ s| ≤ degree r ∧
      |val V t s m - ∑ i, nodes V t r m i ^ s| ≤ ε := by
  have l := (Nat.le_mul_of_pos_left t (Nat.succ_pos r)).trans s₀
  have a := valid (V.col (m*t)) p
  have b := series V t m (p.trans l)
  have d (i : ℕ) : 0 ≤ node V t m i ^ s := pow_nonneg (node_range V p k i).1 _
  have upper : val V t s m ≤ degree r := by
    rw [degree_cast]
    exact (crossed V p k l).trans (mass_le a (Nat.succ_pos r) (h.trans e))
  have z := b.summable.sum_add_tsum_nat_add r
  rw [b.tsum_eq] at z
  have eq : (∑ j, nodes V t r m j ^ s) = ∑ j ∈ range r, node V t m j ^ s := by
    simp only [nodes,if_neg k.ne']
    rw [← Fin.sum_univ_eq_sum_range]
  rw [eq]
  have u₀ : 0 ≤ ∑ j ∈ range r, node V t m j ^ s := sum_nonneg fun i _ => d i
  have t₀ : 0 ≤ ∑' j, node V t m (j+r) ^ s := tsum_nonneg fun i => d _
  have y : val V t s m - ∑ j ∈ range r, node V t m j ^ s =
      ∑' j, node V t m (j+r)^s := by linarith
  rw [abs_of_nonneg (by linarith : 0 ≤ val V t s m),abs_of_nonneg u₀,y,abs_of_nonneg t₀]
  refine ⟨upper,by linarith,?_⟩
  have w := (summable_nat_add_iff r).mpr b.summable
  have q := (summable_nat_add_iff r).mpr (powers_sum a (Nat.succ_pos r))
  refine le_trans (w.tsum_le_tsum (fun j => ?_) q) ((u_tail_power a r).trans h)
  have c := node_range V p k (j+r)
  rw [weights,← pow_mul,mul_comm t]
  exact (pow_le_pow_of_le_one c.1 c.2 s₀).trans
    (pow_le_pow_left₀ c.1 (dominated V p k _) _)

#print axioms nodes_ok
#print axioms dominated
#print axioms crossed
#print axioms truncate

end YMCS.Five.Exterior.Counts
