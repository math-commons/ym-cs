import ColumnMetric
import LinkJetPrice
/-! Contracting with a local column preserves the decay rate of a
slower kernel. The extra exponential pays for the sum over all slots. -/
set_option autoImplicit false
open Filter Topology Finset
open scoped ContDiff Classical
namespace YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
noncomputable section
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
open Cells Schur.Window Schur.Window.Density Assembly
namespace Mixed
variable {N : Shape} {β τ : ℝ} {F : Field N → ℝ} {C : Schur.Cov N}

open Metric
variable {l : ℕ+} {M : Shape} {A : Field (fine l M) → ℝ}
    {D : Schur.Cov (fine l M)} (B : Branch l M β τ A)
variable {p : ℕ} {ρ δ K : ℝ}
open YMCS.Stationary YMCS.HighForm.Series Germ
open Assembly.Moving

namespace Susceptibility
open YMCS.Stationary.Reduced

open Continuation
open YMCS.Pointwise
variable {b r U V X : ℝ} {d : Prop}
variable {R G : ℝ}

open Real

def through (l : ℕ+) (r G V : ℝ) := 4*G*V*multiplicity l r

lemma through_pos (l : ℕ+) (hr : 0 < r) (a : 0 ≤ G) (b : 0 ≤ V) :
    0 ≤ through l r G V := by
  have h := shell_pos l hr
  unfold through multiplicity
  positivity

lemma step_price (hr : 0 < r) (a : 0 ≤ G) (b : 0 ≤ V)
    (x : Scaled l M) (e : AngleSlot M) (i : Slot l M) :
    4*(G*exp (-r*dist x (loc i)))*(V*rateAt l (r+r) e (.inl i)) ≤
      4*G*V*exp (-r*dist x (rawMark l M e))*rateAt l r e (.inl i) := by
  let q := rawMark l M e
  let y := loc i
  have t : exp (-r*dist x y) * exp (-(r+r)*dist q y) ≤
      exp (-r*dist x q) * exp (-r*dist q y) := by
    rw [← exp_add,← exp_add,exp_le_exp]
    have w := mul_le_mul_of_nonneg_left (dist_triangle x y q) hr.le
    rw [dist_comm y q] at w
    linarith
  have c := mul_le_mul_of_nonneg_left t (show 0 ≤ 4*G*V by positivity)
  simp only [rateAt,show marks l M (.inl i) = y from rfl]
  unfold q at c
  linarith only [c]

theorem column_sum (hr : 0 < r) (a : 0 ≤ G) (b : 0 ≤ V)
    (s : Blocks d B (r+r) V) (x : Scaled l M) (e : AngleSlot M)
    {F : Slot l M → Vars M → ℝ}
    (h : ∀ i, Jets d unit (F i) (G*exp (-r*dist x (loc i)))) :
    Jets d unit (fun u => ∑ i, F i u * column B e i u)
      (through l r G V * exp (-r*dist x (rawMark l M e))) := by
  refine (Jets.sum (fun i => (h i).mul (s.cross e i))).mono ?_
  refine (sum_le_sum fun i _ => step_price hr a b x e i).trans ?_
  rw [← mul_sum,through,mul_right_comm (4*G*V) (multiplicity _ _)]
  exact mul_le_mul_of_nonneg_left (column_total l hr e) (by positivity)

def Green (d : Prop) (B : Branch l M β τ A) (r G : ℝ) : Prop :=
  ∀ i j, Jets d unit (inverseEntry B i j) (G * exp (-r * dist (loc i) (loc j)))

theorem path_price (old : Solved τ (fine l M) β D A) (ht : 0 < τ)
    (hr : 0 < r) (a : 0 ≤ G) (b : 0 ≤ V) (s : Blocks d B (r+r) V)
    (g : Green d B r G) (i : Slot l M) (c : AngleSlot M) :
    Jets d unit (YMCS.Pointwise.slope (freeValue B i) (unit c))
      (through l r G V * rateAt l r c (.inl i)) := by
  have m := column_sum B hr a b s (loc i) c (g i)
  rw [dist_comm] at m
  exact m.neg.congr (motion B old ht i c)

end Susceptibility

end Mixed
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
