import LocalBlocks
/-! Analytic price for a link Hessian. There is no incoming-action
norm in this estimate. The two marks are allowed to coincide. -/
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

open Real
variable {b r U : ℝ}

def rateAt (l : ℕ+) (r : ℝ) (e : AngleSlot M) (j : Letter l M) :=
  exp (-r * dist (rawMark l M e) (marks l M j))

def LocalData (l : ℕ+) (r b U : ℝ) : Prop :=
  ∀ (M : Shape) (e : AngleSlot M), ∃ T : Series (Letter l M), Reads b e T ∧
    ∀ j, ‖partialRow (partialRow T (.inr e)) j‖ ≤ U * rateAt l r e j

theorem local_data (l : ℕ+) (hr : 0 < r) :
    ∃ b U, 0 < b ∧ 0 < U ∧ LocalData l r b U := by
  let a : ℝ := 1/6656/l.val
  have ha : 0 < a := by unfold a; positivity
  have fit : (l.val:ℝ)*a ≤ 1/6656 := by
    unfold a
    rw [mul_comm,div_mul_cancel₀ _ (by positivity : (l.val:ℝ) ≠ 0)]
  obtain ⟨b,hb,Y,f⟩ := ScoreRows.recipe ha
  let h := add_nonneg hr.le hr.le
  refine ⟨b,mismatchPrice l ((r+r)+(r+r)) a,hb,by unfold mismatchPrice; positivity,?_⟩
  intro M e
  obtain ⟨N,q,v⟩ := mismatch_rows (M := M) (add_nonneg h h) f ha.le fit
  refine ⟨N e.1,series_read hb e (fun u hu => v u hu e.1),?_⟩
  intro j
  have first := (partial_bound (N e.1) (.inr e) (marks l M) h (rawMark l M e)).2
  rw [show marks l M (.inr e) = rawMark l M e from rfl,dist_self,mul_zero,exp_zero,one_mul] at first
  have last := (partial_bound (partialRow (N e.1) (.inr e)) j (marks l M) hr.le (rawMark l M e)).2
  rw [rateAt,mul_comm,dist_comm]
  exact (boundNorm _ _).trans (last.trans
    (mul_le_mul_of_nonneg_left (first.trans (q _)) (exp_pos _).le))

lemma hol_price {J : Type} [Fintype J] (T : Series J) {z : J → ℂ} (a : ‖z‖ < 1) :
    ‖Hol.eval T z‖ ≤ ‖T‖ :=
  (tsum_of_norm_bounded (absolute T).1.hasSum
    (fun m => Hol.mon_le T m (fun i => (norm_le_pi_norm z i).trans a.le))).trans (absolute T).2

end Susceptibility

end Mixed
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
