import WilsonJoint
/-!
# A single comparison price for all physical square sizes and both traces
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



variable {I : ℕ} {θ : ℝ}

def capFee (s : Scale l m H) (δ w₁ : ℝ) (d : ℕ+) (σ : ℝ) (I : ℕ) :=
  max (max ((3/2:ℝ)*rowFee s δ 1 w₁) (earlyCost s δ w₁ d I))
      (max (excess s δ w₁ d (σ/2) (offset (2*σ) (σ/2) σ) 4 (creditAt σ 1))
        (squareFee s δ w₁ d σ))

def Ceiling (n : ℕ) (s : Scale l m H) (δ w₁ β₀ : ℝ) (d : ℕ+) (σ : ℝ) (I : ℕ) (θ : ℝ) :=
  n/β₀ * capFee s δ w₁ d σ I ≤ θ

lemma cap_nn : 0 ≤ capFee s δ w₁ d σ I :=
  le_trans (cold_nn _ _ _ _ _ _ _ _) ((le_max_right _ _).trans (le_max_right _ _))

lemma Ceiling.short (u : Ceiling n s δ w₁ β₀ d σ I θ) (h : 0 < β₀)
    {o : ℕ} (a : o ≤ n) : Ceiling o s δ w₁ β₀ d σ I θ :=
  (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr a) h.le) cap_nn).trans u

lemma Ceiling.step (u : Ceiling n s δ w₁ β₀ d σ I θ) (h : 0 < β₀) :
    feePerLayer s δ β₀ w₁ n ≤ θ := by
  have a : 3/2*rowFee s δ 1 w₁ ≤ capFee s δ w₁ d σ I :=
    (le_max_left _ _).trans (le_max_left _ _)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ (n:ℝ)/β₀)).trans u)
  rw [feePerLayer,row_unit s δ β₀ w₁]
  exact le_of_eq (by ring)

lemma Ceiling.early (u : Ceiling n s δ w₁ β₀ d σ I θ) (h : 0 < β₀) :
    n/β₀ * earlyCost s δ w₁ d I ≤ θ :=
  (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_left _ _))
    (by positivity : 0 ≤ (n:ℝ)/β₀)).trans u

lemma Ceiling.solo (u : Ceiling n s δ w₁ β₀ d σ I θ) (h : 0 < β₀) (p : 0 ≤ θ) :
    uniformBill n s δ w₁ β₀ d (σ/2) (2*σ) 4 σ I ≤ θ :=
  max_le p (max_le (u.early h)
    ((mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_right _ _))
      (by positivity : 0 ≤ (n:ℝ)/β₀)).trans u))

lemma Ceiling.lag (u : Ceiling n s δ w₁ β₀ d σ I θ) (h : 0 < β₀) :
    n/β₀ * squareFee s δ w₁ d σ ≤ θ :=
  (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_right _ _))
    (by positivity : 0 ≤ (n:ℝ)/β₀)).trans u

#print axioms capFee
#print axioms Ceiling.short
#print axioms Ceiling.step
#print axioms Ceiling.early
#print axioms Ceiling.solo
#print axioms Ceiling.lag
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
