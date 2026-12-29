import LevelOrbitMono
/-!
# Quadratic variation of a spatial series without a linear contribution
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
structure Quad (z : Fin 4 → Config M) (o : Site M) (r b : ℝ) : Prop where
  unit : ∀ p i, ‖z p i‖ ≤ 1
  cancel : ∀ i, ∑ p, z p i = 0
  field : ∀ p, WindowSize (z p) o r b

def Off (z z' : Fin 4 → Config M) (o : Site M) :=
  ∀ p (i : AngleSlot M), i.1.1 ≠ o → z p i = z' p i

theorem mon (hr : 0 < r) (hb : 0 ≤ b) (h₁ : Quad z o r b) (h₂ : Quad z' o r b)
    (off : Off z z' o) (x : Site M) (T : OutputSeries M) (m : AngleSlot M →₀ ℕ) :
    ‖∑ p, (Hol.mon T m (z p) - Hol.mon T m (z' p))‖ ≤
      8*b*exp (-(r/2)*dist (locate x) (locate o)) *
        ((w (fineMark M) hr.le {locate x}).val m * ‖entry m T‖) := by
  by_cases e : ∃ j ∈ m.support, j.1.1 = o
  · obtain ⟨j,hj,j₀⟩ := e
    let d (v : Fin 4 → Config M) := ∑ p, (Hol.mon T m (v p) - Hol.mon T m 0)
    have h : ∑ p, (Hol.mon T m (z p) - Hol.mon T m (z' p)) = d z - d z' := by
      simp only [d,sum_sub_distrib,sub_sub_sub_cancel_right]
    rw [h]
    refine (norm_sub_le _ _).trans ((add_le_add
      (touched hr T x m hb h₁.unit h₁.cancel h₁.field hj j₀)
      (touched hr T x m hb h₂.unit h₂.cancel h₂.field hj j₀)).trans_eq ?_)
    ring
  push Not at e
  have eq (p) : Hol.mon T m (z p) = Hol.mon T m (z' p) := by
    refine congrArg (entry m T * ·) (prod_congr rfl fun i hi => ?_)
    exact off p _ (e _ (mem_sigma.mp (show i ∈ m.support.sigma _ from hi)).1)
  simp only [eq,sub_self,sum_const_zero,norm_zero]
  have h := SpatialCost.pos (w (fineMark M) hr.le {locate x}) m
  positivity

theorem row (hr : 0 < r) (hb : 0 ≤ b) (h₁ : Quad z o r b) (h₂ : Quad z' o r b)
    (off : Off z z' o) (x : Site M) (T : OutputSeries M) :
    ‖∑ p, (Hol.eval T (z p) - Hol.eval T (z' p))‖ ≤
      8*b*exp (-(r/2)*dist (locate x) (locate o)) * cost (w (fineMark M) hr.le {locate x}) T := by
  have s₀ : HasSum (fun m => ∑ p, (Hol.mon T m (z p) - Hol.mon T m (z' p)))
      (∑ p, (Hol.eval T (z p) - Hol.eval T (z' p))) :=
    hasSum_sum fun p _ => ((Hol.series T (h₁.unit p)).hasSum.sub (Hol.series T (h₂.unit p)).hasSum)
  rw [← s₀.tsum_eq]
  exact tsum_of_norm_bounded ((SpatialCost.converges _ _).hasSum.mul_left _)
    (mon hr hb h₁ h₂ off x T)

#print axioms mon
#print axioms row

end Orbit

end YMCS.Level.PureGuard
