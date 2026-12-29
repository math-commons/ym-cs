import LoopMarkedQuietGeometry
/-!
# Separate field-independent constants from physical perimeter and terminal scale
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

structure Constants where
  arc : ℝ
  spill : ℝ
  localLoad : ℝ
  analytic : ℝ

def calibrated (s : Scale l m H) (δ w₁ : ℝ) (d : ℕ+) (μ κ B₀ a₀ : ℝ) : Constants :=
  let G := rowFee s δ 1 w₁
  let c := coefficient d
  let M := c*(3*constant l μ κ B₀*G)
  ⟨13*(M*(3*(c*G))), 2*c*Real.exp (-a₀)*G, M, copies d*(2*chargeUnit s δ 1 w₁)⟩

def Constants.value (K : Constants) (x q : ℝ) :=
  priceError (x*K.arc*q) (x*K.spill) (K.localLoad*q) (x*K.analytic*q)

lemma Constants.value_formula (K : Constants) (x q : ℝ) :
    K.value x q =
    x * (q*(K.arc+K.analytic+4*K.spill*K.localLoad) + x*K.spill*(q*K.arc+2*K.spill)) *
      Real.exp (x*(q*(K.arc+K.analytic)+2*K.spill)) := by
  unfold Constants.value priceError firstError
  congr 1
  · ring
  congr 1
  ring

include π₁ e in
theorem scale_identity (w₁ μ κ B₀ a₀ : ℝ) :
    priceError (balancedPrice n d (rowFee s δ β₀ w₁)
        (3*unitBound l μ κ B₀ (rowFee s δ β₀ w₁) i))
      (coefficient d*(2*n*Real.exp (-a₀)*rowFee s δ β₀ w₁))
      (coefficient d*(3*unitBound l μ κ B₀ (rowFee s δ β₀ w₁) i))
      (r*totalBill s δ β₀ w₁ β) =
    (calibrated s δ w₁ d μ κ B₀ a₀).value (n/β₀) β⁻¹ := by
  have a : (l.val:ℝ)^i * rowFee s δ β₀ w₁ = rowFee s δ 1 w₁ / β := by
    rw [row_unit s δ β₀ w₁,← π₁.scales,div_mul_eq_div_div,
      mul_div_cancel₀ _ (by positivity : (l.val:ℝ)^i ≠ 0)]
  have q := (bill_unit s δ β₀ w₁).1
  simp only [unitBound,mul_assoc (constant _ _ _ _),a]
  simp only [balancedPrice,tag_count e,
    totalBill,q,calibrated,Constants.value,row_unit s δ β₀ w₁]
  congr 1 <;> ring

#print axioms calibrated
#print axioms Constants.value_formula
#print axioms scale_identity
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

