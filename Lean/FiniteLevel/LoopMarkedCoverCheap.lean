import LoopMarkedCoverUnits
/-!
# A linear majorant using only the clearing toll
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
open ScoreRows.Propagation.Assembly
open YMCS.Marked.XJ.Match.Compatible.LocalLift (SingleChart)
open LatticePaths
open YMCS.AbsoluteComposition YMCS.Occurrence YMCS.AbsoluteSeries
open Stable
variable {l : ℕ+} {M N : Shape} {β₀ β τ t b ε δ ξ Z μ₁ H₁ : ℝ}
    {m H R K : ℝ} {s₀ s : Scale l m H}
    {σ : ℝ} {hσ : 0 ≤ σ} {k : ℤ}
    {A : Field (fine l M) → ℝ} {B : Branch l M β τ A}
    {i : ℕ} {G : Dens (fine l M)} {E : Branch l M β τ (candidate i t β A G)}
    {J : Field M → ℂ} {U : (Field N → ℂ) → Field M → ℂ}
    {w₁ B₀ : ℝ}
    {n : ℕ} (C : Panel.Family N n)
    (π₁ : Plan s₀ s R K t b τ δ ξ Z μ₁ H₁ hσ N β₀ k i M β J U)


namespace PairSum
open Panel
open Ink (slot)
variable {r : ℕ} {d : ℕ+} (e : Fin r ≃ Fin (4*n) × Fin d.val)

def radiusFactor (d : ℕ+) := 13 * (Real.log d.val / 2) + 2

def leakageFactor (d : ℕ+) (a : ℝ) :=
  (13*(Real.log d.val / 2)*3 + 4*Real.exp (-a))*coefficient d

lemma capped (n : ℕ) (d : ℕ+) {P T L : ℝ} (a : ℝ)
    (p : 0 ≤ P) (u : 0 ≤ L)
    (h : 2*(P+coefficient d*T) ≤ Real.log d.val) :
    majorizer n d P L T (2*n*Real.exp (-a)*L) ≤
    n*P*radiusFactor d + n*L*leakageFactor d a := by
  have g := coefficient_nn d
  unfold majorizer radiusFactor leakageFactor
  have b : P+coefficient d*T ≤ Real.log d.val / 2 := by linarith
  apply le_trans (b:=13*(n*((Real.log d.val / 2)*(P+3*(coefficient d*L)))) +
    2*(n*P+coefficient d*(2*n*Real.exp (-a)*L)))
  · gcongr
  exact le_of_eq (by ring)

def radiusRate (l d : ℕ+) (w₁ : ℝ) := fillUnit l d w₁ * radiusFactor d

def physicalRate (d : ℕ+) (s : Scale l m H) (δ w₁ a : ℝ) :=
  rowFee s δ 1 w₁ * leakageFactor d a + billWeight d s δ w₁

def ceiling (n : ℕ) (i : ℕ) (d : ℕ+) (s : Scale l m H) (δ w₁ β₀ a η : ℝ) :=
  (n:ℝ) / (l.val:ℝ)^i * η * radiusRate l d w₁ +
  (n:ℝ) / β₀ * physicalRate d s δ w₁ a

#print axioms capped
#print axioms ceiling
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

