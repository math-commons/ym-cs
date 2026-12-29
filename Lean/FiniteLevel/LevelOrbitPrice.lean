import LevelOrbitSum
/-!
# Summed cost in terms of energy, squared distance and a period error
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.Level.Noise
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
open Schur.Window Schur.Window.Density
open ScoreRows.Propagation.VacuumDensity.Mixed
variable {l : ℕ+} {M : Shape} {r K ε β y h a : ℝ}
open ScoreRows.Propagation.VacuumDensity
variable {δ b t s J η : ℝ} {i : Axis} {o x : Site M} {e : Site M × Axis}
variable {T : OutputSeries M} {u v : Config M} {m : AngleSlot M →₀ ℕ}
variable {ι : Type} {f g : ι → ℂ}
namespace Orbit
open Higher Tent
variable {z z' : Fin 4 → Config M}
variable {U V W Y : Field M} {G : Dens M} {ρ : ℝ} {k n : ℕ}
variable {F : Field M → ℝ} {I : Laws M} {g : Frames M} {q d : ℝ}
def price (t r : ℝ) :=
  2*(9*exp (t/2))*(Tent.fee (t/24)*Mixed.volume (t/24)*4+r^2) + 2*Mixed.volume (t/2)

lemma price_nn (ht : 0 < t) (r : ℝ) : 0 ≤ price t r := by
  have y := Mixed.volume_nonneg (by positivity : 0 < t/24)
  have v := Mixed.volume_nonneg (half_pos ht)
  have h := Tent.fee_pos (by positivity : 0 < t/24)
  unfold price
  positivity

private lemma algebra {A B C D E H P Q : ℝ} (a : 0 ≤ A) (b : 0 ≤ B)
    (c : 0 ≤ C) (d : 0 ≤ D) (e : 0 ≤ E) (h : 0 ≤ H) (p : 0 ≤ P) (q : 0 ≤ Q) (j : 0 ≤ J) :
    2*(9*A*(B*(C*(4*E)) + H*(P*D))) + 2*(Q*J) ≤
      (2*(9*A)*(B*C*4+D)+2*Q)*(E+J+P*H) := by
  rw [← sub_nonneg]
  ring_nf
  positivity

theorem sum_cost (ht : 0 < t) (U V : Field M) (r : ℝ) (n : ℕ) :
    ∑ x, cost U V t r n x ≤
      price t r * (energy U + Spread.square U V + exp (-(t/2*n))*Forest.count M) := by
  have ha : 0 < t/24 := by positivity
  have z := Tent.total_bound U ha r n
  rw [show 12*(t/24) = t/2 by ring] at z
  simp only [cost,sum_add_distrib,← mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_left z (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left (sum_bill ht U V) (by norm_num : (0:ℝ) ≤ 2))).trans ?_
  have y := Mixed.volume_nonneg ha
  have v := Mixed.volume_nonneg (half_pos ht)
  have h := Tent.fee_pos ha
  have b := energy_nonneg U
  have c := Spread.square_nn U V
  have d := Forest.count_pos M
  exact algebra (exp_pos _).le h.le y (sq_nonneg _) b d.le (exp_pos _).le v c

def constant (ρ t r J : ℝ) := costAt ρ t * price t r * J

theorem oscillation {s₀ : ℝ} (margin : Margin r q (3*s₀)) (rad : Radius ρ h s₀)
    (live : Live I F (3*s₀)) (inv : Slice.Admitted I.a) (rep : Represents F G ρ (3*s₀))
    (hy : 0 < ρ) (ht : 0 < t) (hj : 0 ≤ J) (row : pays ht.le (J*k) G)
    (wide : ∀ i, 4*n ≤ (M i).val) :
    Spread.Osc F r (constant ρ t r J*k) (exp (-(t/2*n))) := by
  intro U V u v
  have hk : 0 ≤ J*(k:ℝ) := by positivity
  refine (telescope margin rad live inv rep hy ht hk row wide u v).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sum_cost ht U V r n)
    (costAt_nn ρ ht)) hk).trans_eq ?_
  unfold constant
  ring

#print axioms sum_cost
#print axioms oscillation

end Orbit

end YMCS.Level.PureGuard
