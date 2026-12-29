import LoopMarkedBaseResolve
/-!
# Uniform activated difference including arbitrary inherited perturbations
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
namespace Rod
open Ink (slot)
open Panel
variable {m n : ℕ}
variable {r : ℕ} {N M : Shape}


variable (p : Rule n) (a : ℂ) (e : Fin m → Fin n × Color × Color)
    (U V : Finset (Fin m)) (F G H : Series (Fin m))
open NormedSpace
variable {e} {ι : Type} (s : ι → Piece e) (P Q : Finset ι) (i : ι)
variable (J : Finset ι) (d : ℕ+) (level : ι → ℕ) (debt : ι → ℝ)

variable {ι : Type} {d : ℕ+} (g : Fin m ≃ Fin (4*n) × Fin d.val)
    (s : ι → Piece (Panel.labels g)) (J : Finset ι)
    (D : Fin n → Block) (level : ι → ℕ) (debt : ι → ℝ)

variable {p g D F s J level debt}
    (x : Resolution p g D F s J level debt)
variable {Y : Finset ι} (base₀ : Initial p s J Y d level)

include x base₀ in
theorem Resolution.gap {a₀ : ℝ} (b : ‖G‖ ≤ a₀) :
    ‖discount s J * Panel.ruleAt g p D (exp F * exp G) - process p (Panel.factor d) s Y ∅‖ ≤
      Real.exp (((∑ i ∈ J, debt i)-(∑ i ∈ Y, debt i))+a₀)-1 := by
  have h := x.after (exp G - 1) base₀
  rw [mul_sub_one,map_sub,mul_sub] at h
  have u := h.trans (mul_le_mul_of_nonneg_left ((Ink.exp_rest G).trans
    (sub_le_sub (Real.exp_le_exp.mpr b) le_rfl)) (Real.exp_pos _).le)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (discount s J * Panel.ruleAt g p D (exp F)) _).trans
    ((add_le_add u (x.head_price base₀)).trans ?_)
  rw [Real.exp_add]
  exact le_of_eq (by ring)

#print axioms Resolution.gap
end Rod
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

