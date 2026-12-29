import PathPowers
open Matrix Filter Finset Topology
open scoped Classical ComplexConjugate
namespace YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving.Retained.Path
noncomputable section
open Cells YMCS.Ward.Path YMCS.Ward YMCS.AnalyticHistory
open YMCS.AbsoluteSeries YMCS.SpatialCost YMCS.RowSubstitution
open YMCS.AbsoluteComposition YMCS.MeanSeries YMCS.Evaluation
open YMCS.KernelRows YMCS.Torus.WilsonFree
variable {l : ℕ+} {M : Shape} {r t d K C : ℝ} (h : 0 < r)
open scoped Matrix.Norms.L2Operator
open YMCS.SpectralRows
variable {θ s : ℝ} {F : Kernel (fine l M)}

open WilsonFree.Layers
variable {X Y : Mat l M} {G : Kernel (fine l M)}

def breadth := Real.exp 3

def travelRadius (t : ℝ) := breadth*t

def hopCost := shell 1 + 64*Real.exp 1*breadth

lemma breadth_pos : 0 < breadth := Real.exp_pos _

lemma hop_nonneg : 0 ≤ hopCost := add_nonneg (shell_pos _).le
  (mul_nonneg (by positivity) breadth_pos.le)

lemma kernel_norm (N : Shape) (i : Axis) : ‖WilsonFree.kernel (1:Field N) i‖ ≤ 1 := by
  have w := stride_unit N i 1
  rw [stride,pow_one] at w
  exact (CStarRing.norm_of_mem_unitary (show WilsonFree.kernel (1:Field N) i ∈ unitary _
    from ⟨w,_root_.mul_eq_one_comm.mp w⟩)).le

lemma kernel_row (hr : r ≤ 1) (l : ℕ+) (M : Shape) (i : Axis) :
    Rows (geo l M h) (model M (WilsonFree.kernel (1:Field (fine l M)) i)) (shell 1) := by
  apply SpectralRows.initial
  intro x
  refine (WilsonFree.row (hop_range 1 i) (kernel_norm _ i) h.le x).trans ?_
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith))
    (WilsonFree.price_pos (by norm_num : (0:ℝ)<1)).le

def noise (l : ℕ+) (M : Shape) (t : ℝ) (i : Axis) : Mat l M :=
  let Q := part (boundary l M (travelRadius t) t) (travelRadius t)
  hopShift Q i false + hopShift Q i true

def liftHop (l : ℕ+) (M : Shape) (t : ℝ) (i : Axis) : Mat l M :=
  model M (WilsonFree.kernel (1:Field (fine l M)) i) + noise l M t i

structure Range (l : ℕ+) (h : 0 < r) (t : ℝ) : Prop where
  rate : r ≤ 1/l.val
  pos : 0 < t
  small : t ≤ 1
  cap : travelRadius t ≤ 1/4

variable (g : Range l h t)

include g in
lemma funds (M : Shape) :
    WilsonFree.Fits (TwoFields.corners l M) h.le (boundary l M (travelRadius t) t) 1 := by
  have a : 0 < travelRadius t := mul_pos breadth_pos g.pos
  refine boundary_cost (by norm_num : (0:ℝ) ≤ 1) h.le (by rw [one_mul]; exact g.rate) g.pos a ?_
  rw [one_mul,← mul_assoc,← div_eq_mul_inv,← mul_div_assoc]
  have e : Real.exp 3 / travelRadius t * t = 1 := by
    unfold travelRadius breadth
    have f := g.pos
    field_simp
  rw [e]
  norm_num
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving.Retained.Path
