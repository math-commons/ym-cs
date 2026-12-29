import LoopMarkedIncident
/-!
# Geometric summation and survival of the incident error under projection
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
    (C : Contour N)
    (π₁ : Plan s₀ s R K t b τ δ ξ Z μ₁ H₁ hσ N β₀ k i M β J U)

def chargeUnit (s : Scale l m H) (δ β₀ w₁ : ℝ) :=
  price4 s δ (gain s δ) * ((l.val:ℝ) / β₀) * w₁

def totalBill (s : Scale l m H) (δ β₀ w₁ β : ℝ) :=
  2 * chargeUnit s δ β₀ w₁ / β

theorem unit_nn (p : 0 < β₀) (g : 0 ≤ w₁) (d : 0 < δ) :
    0 ≤ chargeUnit s δ β₀ w₁ := by
  have y := fourthScale_nn d (gain_pos s δ).le
  have f := fee_nonneg s d
  have a := tariff_nn s
  unfold chargeUnit price4
  positivity

include π₁ in
theorem Plan.paid (p : 0 < β) (g : 0 ≤ w₁) (d : 0 < δ)
    (h : 2 ≤ l.val) (sq : β*ε^2 = l.val) :
    totalBill s δ β₀ w₁ β + price4 s δ (gain s δ) * ε^4 * reduced l w₁ i ≤
    totalBill s δ β₀ w₁ (β/l.val) := by
  have p₀ : 0 < β₀ := by rw [← π₁.scales]; positivity
  have e : price4 s δ (gain s δ) * ε^4 * reduced l w₁ i =
      chargeUnit s δ β₀ w₁ * l.val / β := by
    rw [chargeUnit,reduced,← π₁.scales]
    conv_rhs => rw [← sq]
    field_simp
    rw [mul_comm (ε^2) β,sq]
    field_simp
  rw [e,totalBill,totalBill]
  have k : (2:ℝ) ≤ l.val := by exact_mod_cast h
  have u := mul_le_mul_of_nonneg_right k (unit_nn (s:=s) p₀ g d)
  field_simp
  linarith

variable {n : ℕ} {q : Fin n → Site (fine l M)}
  {a c : Fin n → Color} {L : Fin n → Model l M ε δ}
  {Y : Series (Var M n)}

def perSlot (L : Fin n → Model l M ε δ) (a c : Fin n → Color) (i : Fin n) :=
  frozen 0 (block M (singleEntry L a c) (fullPair L a c) i)

theorem Calculated.small {v : ℝ} (f : Calculated q a c L Y hσ v) (i : Fin n) :
    ‖incident (deposit Y) i - perSlot L a c i‖ ≤ v := by
  rw [incident,perSlot,← frozen_sub]
  exact (freeze_bound _ (by intro; simp) _).trans ((boundNorm _ _).trans (f i))

#print axioms unit_nn
#print axioms Plan.paid
#print axioms Calculated.small
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
