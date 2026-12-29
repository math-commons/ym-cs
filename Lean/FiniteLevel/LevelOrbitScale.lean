import LevelOrbitLift
/-!
# The existing period budget suffices on every input mesh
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
open YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
variable {D θ τ σ w p δ₀ u₀ : ℝ} {γ : Grid D θ k l.val} {R : Shape3}
  {j i₀ m₀ z₀ d₀ : ℕ} {X : ℕ → Record} {P : Plan l 1} {p₀ : PhaseConstants}
theorem scaling {A x c : ℝ} (size : 8 ≤ x) (hk : 4 ≤ log A)
    (h : log A ≤ c) :
    A^2*x * exp (-(c*x/2)) ≤ 1 := by
  have hx : 0 < x := by linarith only [size]
  have s₁ : A^2 = exp (2*log A) := by
    rw [two_mul,exp_add,exp_log_eq_abs,← sq, sq_abs]
    intro e; rw [e,Real.log_zero] at hk; norm_num at hk
  have s₂ : x ≤ exp x := by linarith only [Real.add_one_le_exp x]
  rw [s₁,exp_neg,← div_eq_mul_inv,div_le_one (exp_pos _)]
  refine (mul_le_mul_of_nonneg_left s₂ (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  nlinarith only [mul_le_mul_of_nonneg_right h hx.le,
    mul_le_mul_of_nonneg_left size (show 0 ≤ log A by linarith only [hk]),
    mul_le_mul_of_nonneg_right hk hx.le]

def Ready (γ : Grid D θ k l.val) :=
  4 ≤ log k ∧ betaAt γ.scheme 0 ≤ (k:ℝ)^2

theorem ready (ht : 0 < θ) :
    ∀ᶠ k in atTop, ∀ γ : Grid D θ k l.val, Ready γ := by
  have z : Tendsto (fun k : ℕ => log (k:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [z.eventually (eventually_ge_atTop 4),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/(π*(θ/2))))] with k a b
  intro γ
  refine ⟨a,?_⟩
  have m : 0 < π * ratio D θ k :=
    mul_pos Real.pi_pos ((half_pos ht).trans_le γ.uniform.1)
  have j : (1:ℝ) ≤ k * (π * ratio D θ k) :=
    ((div_le_iff₀ (by positivity)).mp b).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left γ.uniform.1 Real.pi_pos.le)
        (Nat.cast_nonneg _))
  rw [betaAt,γ.coupling,pow_zero,mul_one,div_le_iff₀ m,sq,mul_assoc]
  exact le_mul_of_one_le_right (by positivity) j

#print axioms scaling
#print axioms ready

end Orbit

end YMCS.Level.PureGuard
