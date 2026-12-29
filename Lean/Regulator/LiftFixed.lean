import LiftChoice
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

lemma forced {P Q : AngleBox M p.c → ℂ} (x : Continuous P) (y : Continuous Q)
    (a : P (origin p M) = Q (origin p M)) (b : ∀ i, Complex.exp (P i) = Complex.exp (Q i)) :
    P = Q := by
  letI := box_connected p M
  have e := lift_small isPreconnected_univ (x.sub y).continuousOn
    (Set.mem_univ (origin p M)) (sub_eq_zero.mpr a) zero_lt_one
    (fun z _ => ⟨0,norm_zero.le,by
      change Complex.exp (P z - Q z) = _
      rw [Complex.exp_sub,b,div_self (Complex.exp_ne_zero _),Complex.exp_zero]⟩)
  exact funext (fun i => sub_eq_zero.mp (norm_le_zero_iff.mp (e i (Set.mem_univ _))))

lemma Anchor.unique {P Q : AngleBox M p.c → ℂ} (x : Anchor p J P) (y : Anchor p J Q) : P = Q :=
  forced x.1 y.1 (x.2.1.trans y.2.1.symm)
    (fun i => mul_left_cancel₀ x.2.2.1 ((x.2.2.2 i).symm.trans (y.2.2.2 i)))

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
