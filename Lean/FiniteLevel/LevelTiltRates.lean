import LevelTiltEnvelope
/-!
# Numerical conditions on the thermal grid for a comparison at fixed local constants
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
variable {I : Laws (fine l M)} {ht : 0 ≤ t} {v η₀ : ℝ}
variable {R θ price : ℝ} {φ : Field M → Field (fine l M) → ℝ}
open Metric
variable {f : TiltData l M}
variable {C D c κ a₀ : ℝ}

structure PhaseConstants where
  K : ℝ
  coeff : 0 < K
  A : ℝ
  offset : 0 ≤ A
  κ : ℝ
  coupling : 0 < κ
  C : ℝ
  error : 0 ≤ C
  c : ℝ
  decay : 0 < c
  d₀ : ℝ
  lower : 0 ≤ d₀
  D : ℝ
  haar : Forest.Prices c D

namespace PhaseConstants
variable (p₀ : PhaseConstants)

def scale (k : ℕ) (t : ℝ) := p₀.K * ((k:ℝ)/t)^2

def exponent (M : Shape) (t : ℝ) := p₀.A * Forest.count M + treePrice M t p₀.C p₀.d₀ p₀.D

def rate := p₀.A + Forest.slope p₀.C p₀.d₀ p₀.D

theorem rate_nonneg : 0 ≤ p₀.rate := by
  unfold rate Forest.slope
  have a₁ := p₀.offset
  have a₂ := p₀.error
  have a₃ := p₀.lower
  have a₄ := p₀.haar.price
  positivity

theorem cost_eq (M : Shape) (t : ℝ) :
    p₀.exponent M t = p₀.rate * Forest.count M + 9/2 * log t := by
  unfold exponent rate Forest.treePrice; ring

structure Fits (k : ℕ) (M : Shape) (s t price : ℝ) : Prop where
  wide : Forest.Wide M
  high : 1 ≤ t
  cap : 16 ≤ s*t
  small : p₀.scale k t ≤ 1
  paid : p₀.scale k t * p₀.exponent M t ≤ price

end PhaseConstants

#print axioms PhaseConstants.rate_nonneg
#print axioms PhaseConstants.cost_eq

end YMCS.Level.PureGuard
