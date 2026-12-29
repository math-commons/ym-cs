import LevelReturnCoherent
import LevelReturnAxis
/-!
# Error budget for replacing thermal log traces by the actual capped integrals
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

def accuracy (k : ℕ) := tolerance (2*k)/131072

lemma small_fee (hk : 16 ≤ K₀) (w₀ : slack K₀ ≤ tolerance (2*K₀))
    (v₀ : 9*log (K₀:ℝ) ≤ t) : 2*exp (-(2*t)) ≤ accuracy K₀ := by
  have p : 0 < (K₀:ℝ) := by exact_mod_cast (show 0 < K₀ by omega)
  have u : -(2*t) ≤ -log ((K₀:ℝ)^18) := by rw [log_pow]; push_cast; linarith
  have y := exp_le_exp.mpr u
  rw [Real.exp_neg (log _),Real.exp_log (by positivity : 0 < (K₀:ℝ)^18)] at y
  refine (mul_le_mul_of_nonneg_left y (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  unfold accuracy
  apply le_trans _ (div_le_div_of_nonneg_right w₀ (by norm_num : (0:ℝ) ≤ 131072))
  unfold slack
  have c := pow_le_pow_left₀ (by norm_num) (show (16:ℝ) ≤ K₀ by exact_mod_cast hk) 3
  field_simp
  nlinarith only [c]

def ReadAt (g : Grid D θ K₀ l.val) (s h σ : ℝ) (d n : ℕ) (G : Logs) (R : Shape3) :=
  ∃ X, Checked g R s h σ d n X ∧ G R = log ‖capTrace s (X n)‖

theorem ReadAt.close {G : Logs} (f : ReadAt g s h σ d n G R)
    (hk : 16 ≤ K₀) (w₀ : slack K₀ ≤ tolerance (2*K₀)) (u : Ready g (s/2) σ) :
    |g.scheme.logs K₀ n R - G R| ≤ accuracy K₀ := by
  obtain ⟨X,k,y⟩ := f
  rw [y]
  exact k.logarithm.trans (small_fee hk w₀ u.2.2.1)

theorem count_close {G F : Logs} (x : |F little - G little| ≤ accuracy K₀)
    (y : |F big - G big| ≤ accuracy K₀)
    (price : exp (FiveBox.offset G) ≤ 3/4*((2*K₀:ℕ):ℝ)) :
    exp (FiveBox.offset F) ≤ ((2*K₀:ℕ):ℝ)+1/8 := by
  have z : FiveBox.offset G - FiveBox.offset F ≥ -(1/4:ℝ) := by
    unfold FiveBox.offset bulk
    unfold accuracy at x y
    linarith only [(abs_le.mp x).2,(abs_le.mp y).1,tol_small (2*K₀)]
  have t : 3/4 ≤ exp (FiveBox.offset G - FiveBox.offset F) := by
    linarith only [z,add_one_le_exp (FiveBox.offset G - FiveBox.offset F)]
  have u := mul_le_mul_of_nonneg_right t (exp_pos (FiveBox.offset F)).le
  rw [← Real.exp_add,sub_add_cancel] at u
  linarith only [u,price]

#print axioms small_fee
#print axioms ReadAt.close
#print axioms count_close

end YMCS.Level.PureGuard
