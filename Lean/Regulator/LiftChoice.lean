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

lemma anchored
    (c : Continuous (fun u : AngleBox M p.c => J.a (expPoint p.t u.val)))
    (n : ∀ u : AngleBox M p.c, J.a (expPoint p.t u.val) ≠ 0) :
    ∃ P, Anchor p J P := by
  letI : SimplyConnectedSpace (AngleBox M p.c) := box_connected p M
  letI : LocallyPathConnectedSpace (AngleBox M p.c) :=
    (box_convex p M).locallyPathConnectedSpace
  have d := n (origin p M)
  change J.a (expPoint p.t 0) ≠ 0 at d
  rw [exp_zero] at d
  let f := fun u : AngleBox M p.c => J.a (expPoint p.t u.val)/J.a 1
  have a : Complex.exp 0 = f (origin p M) := by
    change Complex.exp 0 = J.a (expPoint p.t 0)/J.a 1
    rw [Complex.exp_zero,exp_zero,div_self d]
  have v : Continuous f := c.div_const _
  obtain ⟨P,⟨z,h⟩,_⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    ⟨f,v⟩ a (fun x => (div_ne_zero (n x) d))
  refine ⟨P,P.continuous,z,d,?_⟩
  intro x
  have b : Complex.exp (P x) = f x := congrFun h x
  rw [b,mul_div_cancel₀ _ d]

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
