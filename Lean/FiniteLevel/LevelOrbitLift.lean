import LevelOrbitData
/-!
# An angular criterion for the retained phase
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
namespace Orbit
open Higher Tent
variable {z z' : Fin 4 → Config M}
variable {U V W Y : Field M} {G : Dens M} {ρ : ℝ} {k n : ℕ}
variable {F : Field M → ℝ} {I : Laws M} {g : Frames M} {q d : ℝ}
theorem Size.lift {I : Laws (fine l M)} {G : Dens (fine l M)} {W : Comparison.Window l M}
    {τ D : ℝ} {p₀ : PhaseConstants}
    (sz : Size ρ h d r q) (ht : 0 < t) (hj : 0 ≤ J)
    (p : pays ht.le (J*k) G) (ph : PhaseRows I G ρ h) (inv : Slice.Admitted I.a)
    (wide : ∀ i, 4*n ≤ (fine l M i).val) (period : β * exp (-(t/2*n)) ≤ 1)
    (frames : Spread.SharedFrame W (β/l.val) s (r/2))
    (free : Spread.Test W I (readAt G ρ (3*d)) (r/2) s (β/l.val) (Joint.radius β τ k))
    (budget : Spread.Rates l (constant ρ t r J) τ p₀.κ)
    (paid : p₀.A = 1+D) (hb : 0 < β) (hp : 0 < τ) (hk : 0 < k) :
    Joint.HasLift p₀ k D τ W I s (β/l.val) β := by
  have live := sz.live ht (by positivity) p ph
  have rep : Represents (readAt G ρ (3*d)) G ρ (3*d) :=
    ⟨0,fun V hV => by rw [zero_add,read_eq _ _ hV]⟩
  have osc := oscillation sz.room sz.rad live inv rep sz.hy ht hj p wide
  have cp : 0 ≤ constant ρ t r J := mul_nonneg (mul_nonneg (costAt_nn _ ht) (price_nn ht _)) hj
  refine Spread.to_lift frames inv ?_ ?_ free budget paid period
    (half_pos sz.room.pos) hb hp hk cp
  · obtain ⟨m,c,hc,e⟩ := live.1
    exact ⟨m,c,hc,fun U hU => e U (sz.room.small (small_mono hU (half_le_self sz.room.pos.le)))⟩
  rwa [show 2*(r/2) = r by ring]

#print axioms Size.lift

end Orbit

end YMCS.Level.PureGuard
