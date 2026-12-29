import LevelReturnPath
/-!
# The scalar depth argument controls norms in any common observation space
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
variable {l : ℕ+} {M : Shape} {τ β r q a u s p α K t δ w : ℝ}
  {W : Comparison.Window l M} {A : Field (fine l M) → ℝ}
  {V : Field M} {U : Field (fine l M)}
  {Z : Form (Slice.bare l M τ A V U)}
open Slice.Continuation.Combined.Axial Smoothing.MatrixData
variable {h b ε η : ℝ} {n d : ℕ}
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step YMCS.Marked.FiniteLevel.Depth
open YMCS.Contour YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
open scoped ENNReal
variable {P : Plan l 1} {m : ℕ} {k : ℤ} {I : Laws M}
variable {X : ℕ → Record} {C : Schur.Cov M} {A₀ : Field M → ℝ} {G : Dens M}
variable {D θ σ : ℝ} {K₀ j : ℕ} {g : Grid D θ K₀ l.val} {R : Shape3}
variable {i : ℕ} {x y : Record}
variable {b₀ : ℕ} {z v : ℝ}

variable {E : Type} [NormedAddCommGroup E]

lemma radius_difference (u v w : E) :
    ‖(‖u-w‖ : ℂ) - (‖v-w‖ : ℂ)‖ ≤ ‖u-v‖ := by
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact (abs_norm_sub_norm_le _ _).trans_eq (congrArg norm (sub_sub_sub_cancel_right u v w))

theorem norm_terminal {D : Depth.Data} {S : Depth.Scales}
    (local₀ : Depth.Local D n) (budget : Depth.Budget D S n)
    (u : E) (H : ℕ → E) (init : ‖u-H 0‖ * S.X 0 ≤ D.T 0)
    (step : ∀ i, i < n → ‖H i - H (i+1)‖ ≤ D.h i * D.M i) :
    ‖u - H n‖ ≤ D.T n / S.X n := by
  let B := { D with original := (‖u - H n‖ : ℂ), Z := fun i => (‖H i - H n‖ : ℂ) }
  have b : Depth.Local B n := by
    refine ⟨local₀.t,local₀.m,local₀.initial,local₀.prev,local₀.nn,local₀.real_step,?_,local₀.delay⟩
    intro i hi
    exact (radius_difference _ _ _).trans ((step i hi).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (local₀.m _ hi)) (local₀.nn i hi).1))
  have y : Depth.Budget B S n :=
    ⟨budget.big,budget.pos,budget.carry,budget.dominate,budget.early,budget.late,
      budget.back_cost,budget.back_err⟩
  have a := Depth.terminal b y
    ((mul_le_mul_of_nonneg_right (radius_difference _ _ _)
      (budget.xpos (Nat.zero_le _)).le).trans init)
  simpa only [B,sub_self,norm_zero,Complex.ofReal_zero,sub_zero,Complex.norm_real,
    Real.norm_eq_abs,abs_norm] using a

theorem ActualRoute.variation {I J : Laws M} (f : ActualRoute l s h σ d n X)
    (u : Charged s σ (X 0)) (e : Receipts s σ X n I J) :
    ‖asDensity I - asDensity J‖ ≤ capMass s (X n) / exp (4*(σ*(X n).coupling)) := by
  obtain ⟨H,last,k,j⟩ := e
  have th := Contour.Route.chain f
  have init : ‖asDensity I - H 0‖ * exp (4*(l.val:ℝ)^d*clockAt l d σ X 0) ≤
      capMass s (X 0) := by
    rw [mul_assoc,reset]
    refine (mul_le_mul_of_nonneg_right (k.trans u.2) (exp_pos _).le).trans ?_
    rw [mul_right_comm,← exp_add,neg_add_cancel,Real.exp_zero,one_mul]
  have t := norm_terminal th.real (make_budget th.margins) (asDensity I) H init j
  rw [last] at t
  change _ ≤ capMass s (X n) / exp (4*(l.val:ℝ)^d*clockAt l d σ X n) at t
  rwa [mul_assoc,reset] at t

#print axioms norm_terminal
#print axioms ActualRoute.variation

end YMCS.Level.PureGuard
