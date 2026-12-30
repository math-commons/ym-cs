import WSignalCost
/-!
# Subtracting settled activities from a signed Wilson reading with an explicit cubic error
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

namespace Rod
open Panel
variable {m n : ℕ} {e : Fin m → Fin n × Color × Color}
  {ι : Type} {s : ι → Piece e} {J : Finset ι}
  {d : ℕ+} {level : ι → ℕ} {debt : ι → ℝ}
  {p : Rule n} {M : ℝ} {F : Series (Fin m)}

variable (t : Budget p (Panel.factor d) s J d level debt)
  (b : ∀ j, (∑ k ∈ J, toll s j k) ≤ M) (nn : 0 ≤ M)
  (h : TwoSlots e F)

def externalPrice (D M H A : ℝ) :=
  Real.exp D * (Real.exp H * (Real.exp A-1) + H^3) + priceTwo D M

lemma exp_cubic_price (G : Series (Fin m)) {A H : ℝ}
    (u : ‖F‖ ≤ H) (q : H ≤ 1) (v : ‖G‖ ≤ A) :
    ‖exp F * exp G - quadratic F‖ ≤ Real.exp H * (Real.exp A-1) + H^3 := by
  rw [show exp F * exp G - quadratic F = exp F * (exp G-1) + (exp F-quadratic F) by ring]
  refine (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans ?_) ?_)
  · refine mul_le_mul ((Ink.exp_norm F).trans (Real.exp_le_exp.mpr u))
      ((Ink.exp_rest G).trans (sub_le_sub (Real.exp_le_exp.mpr v) le_rfl))
      (norm_nonneg _) (Real.exp_pos _).le
  exact (cubic (u.trans q)).trans (pow_le_pow_left₀ (norm_nonneg _) u _)

include t b nn h in
theorem Budget.external (G : Series (Fin m)) {A H : ℝ}
    (u : ‖F‖ ≤ H) (q : H ≤ 1) (v : ‖G‖ ≤ A) :
    ‖discount s J * Panel.decode p (Panel.factor d) e 1
      (exp (∑ i ∈ J, (s i).series) * (exp F * exp G)) -
      Panel.decode p (Panel.factor d) e 1 (quadratic F)‖ ≤
    externalPrice (∑ j ∈ J, debt j) M H A := by
  rw [← probe_blank]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (probe p d s J ∅ (quadratic F)) _).trans
    (add_le_add ?_ (t.two b nn h (u.trans q)))
  rw [← map_sub,probe_blank]
  exact (t.control p _ J le_rfl).trans
    (mul_le_mul_of_nonneg_left (exp_cubic_price G u q v) (Real.exp_pos _).le)

#print axioms externalPrice
#print axioms exp_cubic_price
#print axioms Budget.external
end Rod
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
