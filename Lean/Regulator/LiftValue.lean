import LiftAngle
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
noncomputable section
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
open Comparison Comparison.Window
open MeasureTheory Angular
open Forest (Profile LawIndex component)
open Propagation.Assembly.Moving.Sequence (Level Prefix Coupled Sub)
open YMCS.Ward YMCS.Vertices
open Propagation.Assembly.Moving.Sequence
open Retained
open Forest (Tall count)
namespace Combined.Axial
open Real
variable {l : ℕ+} {τ F D V a : ℝ} {k : ℤ} {M : Shape} {n : ℕ} {p : Setup l τ k}

open Forest.Repeated
namespace RegularCover

variable {N : Shape} {γ K μ σ T T₀ T₁ T₂ x y z : ℝ}
  {Q : ℕ → (ℕ → Level) → Prop}

variable {G H : Shape} {m : ℕ+} {B : ℝ} {j : ℕ}
variable {A C E b d ρ : ℝ} {u : Comparison.Budget}

variable {D' C' : ℝ} {m₀ : ℕ}

open YMCS.SignedCover.TiltDisk
variable {J : Laws M} {J' : Laws N} {s : Rect M N}

theorem ReadAt.continuous (y : ReadAt p γ D M F n J)
    (w : FoldBudget l k p.t p.c (rateOut p.s₂) γ D K μ) :
    Continuous (fun u : AngleBox M p.c => J.a (expPoint p.t u.val)) ∧
      ∀ u : AngleBox M p.c, J.a (expPoint p.t u.val) ≠ 0 := by
  obtain ⟨A,i⟩ := y
  cases i with
  | start =>
    have z : Continuous (expPoint (M := M) p.t) :=
      continuous_iff_continuousAt.mpr (fun u => limit_fields (exp_at p.t u))
    refine ⟨(density_continuous F k).comp (z.comp continuous_subtype_val),?_⟩
    intro u
    change density F k (expPoint p.t u.val) ≠ 0
    rw [density]
    apply mul_ne_zero (Complex.ofReal_ne_zero.mpr (exp_pos _).ne')
    have g := small_entry w u.property
    apply norm_ne_zero_iff.mp
    rw [Forest.WilsonBall.det_norm]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr (nonsingular g))
  | next B E W prev he rad step hs d =>
    have h := d.live .signed
    refine ⟨continuous_iff_continuousAt.mpr (fun u => ?_),
      fun u => h.2 _ (u.property.trans_lt p.room.strict)⟩
    exact (h.1 _ (u.property.trans_lt p.room.strict)).continuousAt.comp
      continuous_subtype_val.continuousAt

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
