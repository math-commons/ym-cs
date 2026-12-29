import PathGauge
import StraightSpin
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

variable (g : Range l h t)

variable (z : Leg l M)

open Conversion
variable {J : ℝ} (ds : Conversion.Disk t J)


def floorGap (l : ℕ+) := 1/(20*l.val:ℝ)

lemma floor_pos (l : ℕ+) : 0 < floorGap l := by unfold floorGap; positivity

lemma floor_small (l : ℕ+) : floorGap l ≤ 1 := by
  unfold floorGap
  rw [div_le_iff₀ (by positivity)]
  linarith [show (1 : ℝ) ≤ l.val by exact_mod_cast l.property]

lemma free_leg {u : ℝ} (p : u ∈ Set.Icc (0:ℝ) 1) :
    Free l.val (floorGap l) (z.atTime 1 u) := by
  refine ⟨z.radius 1 u,z.high p,fun x => ?_⟩
  rw [show 5 * floorGap l * ‖x‖ = ‖x‖ / (4*l.val:ℝ) by
    unfold floorGap
    field_simp
    ring]
  rw [div_le_iff₀ (by positivity),mul_comm]
  exact z.low p x

include h g ds in
lemma certified :
    Control l h t l.val (floorGap l) (matrixCost l)
      (fun V => (z.beginOp (spread l V)).det) (fun V => (z.endOp (spread l V)).det) := by
  let D : Domain M := ⟨{V | rightField l t V},near_field h g ds M⟩
  refine ⟨startAt z t,slope z t,boundaries h g z ds,?_,D,?_⟩
  · exact KernelRows.mono (slope_bound h g z).whole (le_add_of_nonneg_left (initial_nn l))
  intro u a
  exact ⟨gauge z D (fun _ p => p) u,_,free_leg z a,(line_bound h g z a).change⟩

include h g ds in
lemma all_legs : Tests l h t l.val (floorGap l) (matrixCost l) := by
  intro M
  have a := certified h g (axisZ l M) ds
  have b := certified h g (axisY l M) ds
  have c := certified h g (axisX l M) ds
  simp only [first_detector,endZ] at a
  simp only [endY] at b
  simp only [endX] at c
  have one_det (N : Shape) : (determinant 1 : Field N → ℂ) = fun V => (dirac V).det := by
    funext V
    simp [determinant]
  rw [one_det M,one_det (fine l M)]
  exact ⟨_,_,a,b,c⟩
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving.Retained.Path
