import CircuitLipschitz
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
/-!
# Condition the complex density before taking any absolute values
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
variable {l : ℕ+} {M : Shape} {τ β r q a u s p α K t δ w : ℝ}
  {W : Comparison.Window l M} {A : Field (fine l M) → ℝ}
  {V : Field M} {U : Field (fine l M)}
  {Z : Form (Slice.bare l M τ A V U)}
open Slice.Continuation.Combined.Axial Smoothing.MatrixData
variable {h b ε η : ℝ} {n d : ℕ}
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step YMCS.Marked.FiniteLevel.Depth
open YMCS.Contour YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
open scoped ENNReal
variable {P : Plan l 1} {m : ℕ} {k : ℤ} {I : Laws M}
variable {X : ℕ → Record} {C : Schur.Cov M} {A₀ : Field M → ℝ} {G : Dens M}
variable {D θ σ : ℝ} {K₀ j : ℕ} {g : Grid D θ K₀ l.val} {R : Shape3}
variable {i : ℕ} {x y : Record}
variable {b₀ : ℕ} {z v : ℝ}

namespace Probe
variable {S K B : ℝ}

namespace Replica
open scoped ComplexConjugate
variable {V₁ V₂ : Field M} {N : ℕ} {g₁ g₂ : SU}

namespace LinearDegree
open SiteCut.Paired
variable {w x₁ y₁ : ℝ} {m : ℕ}

namespace Compressed
variable {b₁ : Fin N → Fin 5}

variable {L : Shape} {T : Field L → Field M}
open Signal

open SiteCut SiteCut.Paired.Axes
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial

namespace Based
open YMCS.LatticePaths
variable {U : Field L → Field M} {J : Laws L}

section
variable {A B : Type} [MeasurableSpace A] [MeasurableSpace B] {μ : Measure A}
variable [IsProbabilityMeasure μ]
  {f : A → ℂ} {Q : A → B} {F : B → ℂ}

abbrev given (Q : A → B) := MeasurableSpace.comap Q inferInstance

def partialMean (μ : Measure A) (Q : A → B) (f : A → ℂ) :=
  MeasureTheory.condExp (given Q) μ f

omit [IsProbabilityMeasure μ] in
lemma partial_int :
    Integrable (partialMean μ Q f) μ := integrable_condExp

theorem conditional (q : Measurable Q) (a : Measurable F) (i : Integrable f μ)
    (t : Integrable (fun x => F (Q x)*f x) μ) :
    (∫ x, F (Q x)*f x ∂μ) = ∫ x, F (Q x)*partialMean μ Q f x ∂μ := by
  have y : given Q ≤ (inferInstance : MeasurableSpace A) := q.comap_le
  have z : StronglyMeasurable[given Q] (fun x => F (Q x)) :=
    (a.comp (comap_measurable Q)).stronglyMeasurable
  rw [← integral_condExp (f:=fun x => F (Q x)*f x) (μ:=μ) y]
  exact integral_congr_ae (condExp_bilin_of_stronglyMeasurable_left
    (ContinuousLinearMap.mul ℝ ℂ) z t i)

end

#print axioms conditional

end Based

end Compressed

end LinearDegree

end Replica

end Probe
end YMCS.Level.PureGuard
