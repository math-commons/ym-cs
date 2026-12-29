import LevelTailTotal
/-!
# A second-order limit recovers the original finite increment with the same error
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.Level.Noise
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
open Schur.Window Schur.Window.Density
open ScoreRows.Propagation.VacuumDensity.Mixed
variable {l : ℕ+} {M : Shape} {r K ε β y h a : ℝ}
open ScoreRows.Propagation.VacuumDensity
variable {δ b t s J η : ℝ} {i : Axis} {o x : Site M} {e : Site M × Axis}
variable {T : OutputSeries M} {u v : Config M} {m : AngleSlot M →₀ ℕ}
variable {ι : Type} {f g : ι → ℂ}
namespace Higher
def prediction (D : ℝ → ℝ) (t : ℝ) :=
  (2-t) * (D t / t^2) - (1-t) * (D (t/2) / (t/2)^2)

lemma from_comb {D : ℝ → ℝ} (h : 0 < t)
    (e : ‖comb t (fun s => D s)‖ ≤ t^2 * J) : D 1 ≤ prediction D t + J := by
  have y := (Complex.re_le_norm _).trans e
  simp only [comb,Complex.add_re,Complex.sub_re,Complex.real_smul,Complex.re_ofReal_mul,
    Complex.ofReal_re] at y
  have z : t^2 * prediction D t = (2-t)*D t - 4*(1-t)*D (t/2) := by
    unfold prediction
    field_simp
    ring
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos h)
  linarith only [y,z]

theorem recover {D : ℝ → ℝ} (p : Tendsto (fun t => D t / t^2) (𝓝[>] 0) (𝓝 b))
    (e : ∀ t, 0 < t → t ≤ 1 → ‖comb t (fun s => D s)‖ ≤ t^2 * J) :
    D 1 ≤ b + J := by
  have t₀ : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have t₁ : Tendsto (fun s : ℝ => s/2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using t₀.div_const 2
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact half_pos (show 0 < s from hs)
  have y : Tendsto (prediction D) (𝓝[>] 0) (𝓝 ((2-0)*b-(1-0)*b)) :=
    ((tendsto_const_nhds.sub t₀).mul p).sub ((tendsto_const_nhds.sub t₀).mul (p.comp t₁))
  rw [show (2-0)*b-(1-0)*b = b by ring] at y
  refine ge_of_tendsto (y.add_const J) ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
    with s hs sm
  exact from_comb hs (e s hs (le_of_lt sm))

#print axioms from_comb
#print axioms recover

end Higher

end YMCS.Level.PureGuard
