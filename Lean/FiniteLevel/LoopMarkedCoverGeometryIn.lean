import LoopMarkedCoverPower
/-!
# The entire geometric test on the input sites alone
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

variable (w : ∀ j k : Fin n, Choice C.rule j k) {μ κ α a : ℝ}
    (p : 2 ≤ l.val) (v : 0 < μ)
    {J' : Field (fine l M) → ℂ} {U' : (Field N → ℂ) → Field (fine l M) → ℂ}
    (old : Plan s₀ s R K t b τ δ ξ Z μ₁ H₁ hσ N β₀ k i (fine l M) β J' U')

def Distant (l : ℕ+) (i : ℕ) (σ α : ℝ) := 0 < α ∧
  ∀ j k, ¬ (w j k).claimed → α ≤ σ*gap (C.origin j) (C.origin k) / (l.val:ℝ)^i

def creditAt (σ α : ℝ) := saving α - 6*σ

include p in
theorem Distant.exclude (h : Distant C w l i σ α) :
    Avoid C w l i σ (creditAt σ α) := by
  intro j k y u
  rw [creditAt,sub_add_cancel]
  exact (power_save p h.1 u).trans (mul_le_mul_of_nonneg_left (h.2 j k y) (by positivity))

include p v in
theorem initial (h : Reach C w σ μ κ) (g : Distant C w l i σ α) :
    Geometry C w μ (offset κ μ σ) π₁ (creditAt σ α) :=
  along C π₁ w p v h (g.exclude C w p)

#print axioms Distant
#print axioms Distant.exclude
#print axioms initial
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

