import LoopMarkedQuietClean
/-!
# A corrected analytic estimate for two Wilson traces before imposing geometry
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
open Matrix
namespace PairSum
open Ink (slot)
open Rod (Piece lives footprint)
variable {m n : ℕ}
variable {r : ℕ} {N M : Shape}


variable {d : ℕ+} (g : Fin m ≃ Fin (4*n) × Fin d.val)
    (i j : Fin n) (D : Fin n → Block) (y : ℝ)
    (p : Panel.Rule n)
variable {h : ℕ}
    (R : Fin h → MatrixAt n) (w : ∀ i j : Fin n, Choice p i j)
variable (x : Fin n) (u : Fin h) (k : Item n h)

variable {L T P H : ℝ}
    (l : 0 ≤ L)
    (z : ∀ u, symmetric (R u) ∧ ∀ j, ∑ i, |R u j i| ≤ L)
    (c : ∀ x, timeHalo p R w x ≤ T)
    (leak : crossSum p R w ≤ H)
variable (a : 0 ≤ T) (b : 0 ≤ H) (m₀ : Price g 1 p R w) (u₀ : Orthogonal p w g R)

open NormedSpace
include l z c leak a b m₀ u₀ in
theorem blank_estimate {F G : Series (Fin m)} {A : ℝ}
    (H₀ : F = ∑ u, polynomial (Panel.labels g) (R u))
    (err : ‖G‖ ≤ A) :
    ‖(Real.exp (PairSum.rate p R w) : ℂ) *
      Panel.ruleAt g p 1 (exp F * exp G) - p.fn 1‖ ≤
      priceError (balancedPrice n d L T) (coefficient d*H) (coefficient d*T) A := by
  have c₀ := coefficient_nn d
  have t := resolution g 1 p R w m₀ H₀
  have j := clean_price g p R w l z c leak a b m₀ u₀
  have q₀ : 0 ≤ balancedPrice n d L T := by unfold balancedPrice; positivity
  have g₀ := all_bound g p R w l z c leak
  rw [← positive_factor g 1 p R w]
  exact (t.error G err j).trans (price_error q₀ (by positivity) (by positivity)
    ((norm_nonneg _).trans err) g₀)

#print axioms blank_estimate
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

