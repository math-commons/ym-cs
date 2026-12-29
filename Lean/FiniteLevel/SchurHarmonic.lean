import SchurJoinSquare
/-!
# Uniform harmonic cost through each genuine Gaussian step
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Block

open scoped RealInnerProductSpace

open YMCS.Torus YMCS.Torus.Cells YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Slice
open YMCS.Torus.Prediction
open YMCS.Ward.Path YMCS.HighForm.Series
open Filter
open scoped Topology
variable {M : Shape} {l : ℕ+} {β τ : ℝ}
variable {C : Schur.Cov (fine l M)} {A : YMCS.Torus.Field (fine l M) → ℝ}
variable (B : Branch l M β τ A)
variable (old : Solved τ (fine l M) β C A) (ht : 0 < τ)
variable (W : Form (Slice.bare l M τ (normalizedAction β A) 1 1))
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {J : E →L[ℝ] Fields M}

def Balanced (τ β : ℝ) (J : E →L[ℝ] Fields M) : Prop :=
  ∀ z c i, β * (mean (J z) c i)^2 ≤ 2 * τ * ‖z‖^2

variable (h : Readout (metric (β/l.val) (Schur.step l M τ C)) J)
include old ht h

theorem paid_predict (z : WithLp 2 (E × Space2 l M)) (c i : Axis) :
    β/l.val/τ * (mean (J z.ofLp.1) c i - l.val*mean (combine B W J z) c i)^2 ≤ ‖z‖^2 := by
  have hb := (Schur.history (solved_history old)).1
  rw [← mean_predict,← mean_sub]
  refine (mean_cost (by positivity : 0 ≤ β/l.val/τ) _ _ _).trans ?_
  refine (cost_split B old ht W (J z.ofLp.1) z.ofLp.2).trans ?_
  rw [WithLp.prod_norm_sq_eq_of_L2]
  exact add_le_add (h.contract
    (metric_energy (Schur.pos_step ht (Schur.history (solved_history old)).2.1)).symm z.ofLp.1) le_rfl

theorem balanced_step (l3 : 3 ≤ l.val) (a : Balanced τ (β/l.val) J) :
    Balanced τ β (combine B W J) := by
  intro z c i
  have p := (Schur.history (solved_history old)).1
  have q := a z.ofLp.1 c i
  have v : ‖z.ofLp.1‖ ^ 2 ≤ ‖z‖^2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have w := mean_step ht (by positivity : 0 < β/l.val) (by exact_mod_cast l3 : (3:ℝ) ≤ l.val)
    (sq_nonneg ‖z‖) (q.trans (mul_le_mul_of_nonneg_left v (by positivity))) (paid_predict B old ht W h z c i)
  rwa [mul_div_cancel₀ β (by positivity : (l.val:ℝ) ≠ 0)] at w

#print axioms paid_predict
#print axioms balanced_step

end YMCS.Curvature.Block
