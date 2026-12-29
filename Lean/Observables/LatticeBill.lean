import LatticeTriple

/-!
# The doubly exponential decay dominates all eight reflected copies
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Discrete
open Padding
open Five.Exterior.Slab.AlongTime.Lattice (Ready Charge width height height_step width_height fits allowance allowance_pos budget budget_decay)
open Torus Torus.ShortTrace Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ hiding budget
open XJ.Match.Cross.Gram.Board
open XJ.Match hiding width
open LengthChange (Port rect count side mass)
open XJ.Match.Cross.Gram
open Shell.Unpaired hiding width
open Chart (dim)
open Stress (leafLog bareList bare_valid unitWeight)
variable {β ε α K H L R C η μ S : ℝ} {l : ℕ}
variable {n j m t s a b c u d r i : ℕ}
variable {T : Finset Vertex} {w : Mesh 1} {p : Fin m → Label}
variable {A : Fin m → Site (rect a b r r)} {D : Fin m → Site (rect a b r s)}
variable {ι : Type*} {φ : Filter ι} {G : ι → Mesh 1} {N M J : ι → ℕ}
variable {P : Pattern m} {Q E : Finset Vertex → Prop}

lemma budget_nn (K : ℝ) (i : ℕ) : 0 ≤ budget K i := by
  have := allowance_pos i
  unfold Five.Exterior.Slab.AlongTime.Lattice.budget
  positivity

lemma budget_two (i : ℕ) : budget 2 i ≤ 1/4 := by
  have h := Five.Exterior.Slab.AlongTime.Lattice.allowance_small i
  unfold Five.Exterior.Slab.AlongTime.Lattice.budget
  linarith

lemma budget_step (K : ℝ) (q : 5 ≤ i) : budget K (i+1) ≤ budget K i/32 := by
  have eq : budget K (i+1) = budget K i * exp (-(2:ℝ)^i) := by
    unfold Five.Exterior.Slab.AlongTime.Lattice.budget Five.Exterior.Slab.AlongTime.Lattice.allowance
    rw [pow_succ (2:ℝ) i,show -((2:ℝ)^i*2) = -2^i + -2^i by ring,exp_add]
    ring
  have b : (32:ℝ) ≤ 2^i := by
    rw [show (32:ℝ) = 2^5 by norm_num]
    exact pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) q
  rw [eq,exp_neg,← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (budget_nn K i) (by norm_num)
    (b.trans (by linarith [add_one_le_exp ((2:ℝ)^i)]))

def bill (H K : ℝ) (i : ℕ) := toll (8^i*H) (budget K i)

lemma bill_nn (H K : ℝ) (i : ℕ) : 0 ≤ bill H K i := by
  unfold bill toll
  positivity

lemma root_step (p : 0 ≤ H) (q : 5 ≤ i) :
    √((8*H)*(4*budget K (i+1))) ≤ (1/2)*√(H*(4*budget K i)) := by
  have u := budget_nn K i
  apply le_of_sq_le_sq _ (by positivity)
  have v := budget_nn K (i+1)
  rw [Real.sq_sqrt (by positivity),mul_pow,Real.sq_sqrt (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (budget_step K q) p]

lemma bill_step (p : 0 ≤ H) (q : 5 ≤ i) : bill H K (i+1) ≤ (1/2)*bill H K i := by
  let U := (8:ℝ)^i*H
  have j : 0 ≤ U := by unfold U; positivity
  unfold bill toll
  rw [pow_succ',mul_assoc 8,mul_left_comm 2 8,mul_left_comm 2 8,
    mul_add (1/2),mul_add (1/2)]
  exact add_le_add (add_le_add (root_step j q) (root_step (by positivity) q))
    (root_step (by positivity) q)

lemma bill_decay (p : 0 ≤ H) (K : ℝ) : Tendsto (bill H K) atTop (𝓝 0) := by
  suffices Summable (bill H K) from this.tendsto_atTop_zero
  apply summable_of_ratio_norm_eventually_le (by norm_num : (1:ℝ)/2 < 1)
  filter_upwards [eventually_ge_atTop 5] with i q
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (bill_nn ..),abs_of_nonneg (bill_nn ..)]
  exact bill_step p q

#print axioms budget_nn
#print axioms budget_two
#print axioms budget_step
#print axioms bill_nn
#print axioms root_step
#print axioms bill_step
#print axioms bill_decay

end YMCS.Marked.InfiniteBox.Discrete
