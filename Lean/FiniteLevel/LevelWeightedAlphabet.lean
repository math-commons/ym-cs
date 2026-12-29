import LevelWeightedRow
/-!
# Coordinate words for long-range whitening
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Weighted
open YMCS.Torus YMCS.Torus.Vacuum Slice
open Cells Schur.Estimate YMCS.LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series YMCS.Degrees YMCS.RootCount
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
variable {l : ℕ+} {M : Shape} {m H : ℝ} {t δ C : ℝ}
    {s : Scale l m H} {G : RootIndex l M → HighSeries l M} {q : ℕ}
variable {V : Field M} {U : Field (fine l M)} {τ β : ℝ}
    {F : Space2 l M → ℝ} {W : Form F} {k : ℤ}
    {L : Origin l M → HighSeries l M} {D : Site (fine l M) → HighSeries l M}
variable {ε J : ℝ} {n : ℕ}
open YMCS.HighForm.Series YMCS.MeanSeries YMCS.SpatialCost YMCS.RowSubstitution WilsonFree
open Slice.Continuation
variable {α B z r ρ : ℝ}
variable (b : Bound s W) (p : 0 ≤ z)
include b p
theorem priced (i : Free l M) (e : Axis) :
    cost (w (markAt l M) s.disk.data.pos.le {locate i.val.1}) (whitened W z i e) ≤ gain l m H s.α * z := by
  rw [whitened]
  refine (sumCost _ _ _).trans ?_
  have h (k : Axis) := b.rows i (fun _ => unitAxis k)
    (fun _ => (axis_norm k).le)
  refine (sum_le_sum (g := fun _ => z * (rowBound l m H s.α * 1)) fun k _ => ?_).trans_eq ?_
  · refine (sumCost _ _ _).trans ((sum_le_sum fun j _ => term_cost W s.disk.data.pos.le p s.rate i j k e).trans ?_)
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (h k) p
  · simp [Axis,gain]
    ring

theorem priced_all :
    WilsonFree.Fits (markAt l M) s.disk.data.pos.le (highInput W z) (gain l m H s.α * z) := by
  intro e i
  rw [highInput]
  split
  · rw [zeroCost]; exact mul_nonneg (gain_pos s.decay _).le p
  next t => exact priced b p ⟨e,t⟩ i

theorem reads (e : gain l m H s.α * z ≤ 1)
    (u : Slot l M → ℝ) (h : ∀ j, |u j| ≤ 1) :
    WilsonFree.Reads (highInput W z) (unitPoint u h) (fill (offset W z (wave u))) := by
  refine ⟨?_,eval_high W u h z⟩
  intro i j
  have t := (contract (unitPoint u h) (highInput W z i j)).trans
    ((boundNorm _ _).trans ((priced_all b p i j).trans e))
  change ‖evaluate _ _‖ ≤ _ at t
  rwa [eval_high,Complex.norm_real,Real.norm_eq_abs] at t

#print axioms priced
#print axioms priced_all
#print axioms reads

end Weighted

end YMCS.Level.PureGuard
