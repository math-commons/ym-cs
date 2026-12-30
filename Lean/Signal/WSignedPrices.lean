import WSignedStrength
import WSignedLoss
/-! Uniform bounds at one finite refinement. The cap and exit term may use different distances. -/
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
namespace Signal
open PairSum
open YMCS.Torus.WilsonLoop.Profile
open YMCS.Torus.WilsonLoop.Marked.Ball.Selection
variable {l : ℕ+} {m H : ℝ} (s : Scale l m H) (δ w b σ : ℝ) (d : ℕ+)
    {β x α z A B C ε : ℝ} {a n N j h : ℕ}

open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial (Setup)
variable {τ η ρ θ : ℝ} {k : ℤ} (P : Setup l τ k)

structure Prices (W η H' β θ ε δ A B C : ℝ) (d : ℕ+) (n N a : ℕ) : Prop where
  small : ε ≤ 1/2
  trial : 0 < A
  unit : A ≤ 1
  light : 0 ≤ B
  strong : 128*B < A
  cap_one : C ≤ 1
  coeff : coefficient d*C ≤ 1
  all : ∀ j : ℕ, j < N →
    cap a P.s₂ P.ε (β*l.val^n) W (rateOut P.s₂) N j ≤ B*(1+Real.log (zoom N j))
  active : ∀ j : ℕ, j < N → δ^2*N ≤ (j:ℝ) →
    B*(1+Real.log (zoom N j)) ≤ C
  distant : ∀ j : ℕ, j < N → N ≤ 8*(j+1) →
    B*(1+Real.log (zoom N j)) ≤ A/100
  error : ∀ j : ℕ, j < N → δ^2*N ≤ (j:ℝ) →
    transferError (fee a n d P.s₂ P.ε W (β*l.val^n) β P.c (rateOut P.s₂) C)
      ε θ H' η β P N j ≤ A^2/200

def cost (W : ℝ) := logCost P.s₂ P.ε W (rateOut P.s₂)

lemma cost_pos (W : ℝ) : 0 < cost P W := logCost_pos _ _ _ _

def goodAngle (W C A x : ℝ) (d : ℕ+) (h : ℕ) (α : ℝ) :=
  tolerance x α ≤ 1/2 ∧
    16 * residue W P.c d l (10*α*h) C + 36*tolerance x α < A^2/400

variable {W H' : ℝ}

lemma fee_late (g : 2 ≤ l.val) (y : 0 < h) (u : 0 < α)
    (r : goodAngle P W C A x d h α) :
    ∀ᶠ z : ℝ in 𝓝[>] 0, ∀ᶠ n in atTop,
      16 * fee (side l h (10*α) n) n d P.s₂ P.ε W (10*h/z*l.val^n) (10*h/z)
        P.c (rateOut P.s₂) C + 36*tolerance x α < A^2/400 := by
  have t := ((fee_limit P.s₂ P.ε W P.c (rateOut P.s₂) d g y u C).const_mul 16).add_const
    (36*tolerance x α)
  exact eventually_curry_iff.mp (t.eventually (gt_mem_nhds r.2))

lemma small_product (x : ℝ) (p : 0 < A) :
    ∀ᶠ z : ℝ in 𝓝[>] 0, x*z < A := by
  have t : Tendsto (fun z : ℝ => z) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  exact (t.const_mul x).eventually (gt_mem_nhds (by simpa only [mul_zero] using p))

#print axioms fee_late

end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
