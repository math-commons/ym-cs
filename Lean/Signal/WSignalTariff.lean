import WSignalFamily
import LoopMarkedLagSquare
/-!
# Fixed upper-bound parameters for passing from the tube to the uncut Wilson ratio
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball.Slot
open YMCS.Triple YMCS.Torus.Vacuum
open Cells Slice Slice.Continuation Comparison Prediction
open YMCS.MeanSeries YMCS.Ward.Path
open ScoreRows.Propagation ScoreRows.Propagation.Assembly.Moving
open YMCS.AbsoluteComposition YMCS.Occurrence YMCS.AbsoluteSeries
open YMCS.SpatialCost YMCS.Evaluation YMCS.RowSubstitution
open Stable
open scoped Matrix.Norms.L2Operator
open Matrix NormedSpace

open ScoreRows.Propagation.Assembly
open YMCS.Marked.XJ.Match.Compatible.LocalLift (SingleChart)
open LatticePaths
variable {l : ℕ+} {M N : Shape} {β₀ β τ t b ε δ ξ Z μ₁ H₁ : ℝ}
    {m H R K : ℝ} {s₀ s : Scale l m H}
    {σ : ℝ} {hσ : 0 ≤ σ} {k : ℤ}
    {A : Field (fine l M) → ℝ} {B : Branch l M β τ A}
    {i : ℕ} {G : Dens (fine l M)} {E : Branch l M β τ (candidate i t β A G)}
    {J : Field M → ℂ} {U : (Field N → ℂ) → Field M → ℂ}
    {w₁ B₀ : ℝ}
    {n : ℕ} (C : Panel.Family N n)
    (π₁ : Plan s₀ s R K t b τ δ ξ Z μ₁ H₁ hσ N β₀ k i M β J U)


namespace Signal
open YMCS.Curvature.Block
open scoped RealInnerProductSpace

open PairSum
def cap (a : ℕ) (s : Scale l m H) (δ β₀ w₁ σ : ℝ) (S j : ℕ) :=
  ((4*a+4*a:ℕ):ℝ) * zone σ S j * PairSum.rowFee s δ β₀ w₁

def fee (a i : ℕ) (d : ℕ+) (s : Scale l m H) (δ w₁ β₀ β b σ H₀ : ℝ) :=
  exchangeError (4*a+4*a) (d.val*(4*(4*a+4*a))) i d s δ w₁ β₀ β (σ/2)
      (PairSum.offset (2*σ) (σ/2) σ) 4 b H₀ +
    3/2 * (H₀ * (i * PairSum.rowFee s δ β₀ w₁))

def corr (D : Panel.Family N n) :=
  if h : ∃ P, Realized (C.combine D) π₁ P
  then volumePair (PairSum.mixed (n:=n) (o:=n) h.choose)
  else 0

def gramAt (x y : Site N) (j q : Axis) (a : ℕ) :=
  corr (Panel.single (squareLoop x j q a)) π₁ (Panel.single (squareLoop y j q a))

def main (Q : ℝ) : ℂ := 1 + ((3/2*Q^2 : ℝ):ℂ)

#print axioms cap
#print axioms fee
#print axioms gramAt
#print axioms main
end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
