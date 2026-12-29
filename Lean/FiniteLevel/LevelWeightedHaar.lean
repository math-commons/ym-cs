import LevelWeightedShift
/-!
# Haar contribution on general whitening forms
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Weighted
open YMCS.Torus YMCS.Torus.Vacuum Slice
open Cells Schur.Estimate YMCS.LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series YMCS.Degrees YMCS.RootCount
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
variable {l : ℕ+} {M : Shape} {m H : ℝ} {t δ C : ℝ}
    {s : Scale l m H} {G : RootIndex l M → HighSeries l M} {q : ℕ}
variable {V : Field M} {U : Field (fine l M)} {τ β : ℝ}
    {F : Space2 l M → ℝ} {W : Form F}
    {L : Origin l M → HighSeries l M} {D : Site (fine l M) → HighSeries l M}
variable {ε J : ℝ} {n : ℕ}
open YMCS.HighForm.Series YMCS.MeanSeries YMCS.SpatialCost YMCS.RowSubstitution WilsonFree
open Slice.Continuation
variable {α B z r ρ : ℝ}
variable (b : Bound s W)
include b
lemma length_est {z : ℝ} (p : 0 ≤ z) (j : Free l M) :
    BoundAt s j.val.1 (lengthSeries W s z j) (3*(amp s*z)^2) := by
  have f (i) : cost (w (markAt l M) s.disk.data.pos.le {locate j.val.1})
      (s.σ • whitened W z j i) ≤ amp s*z := by
    rw [scaleCost,abs_of_pos s.window.hp,amp,mul_assoc]
    exact mul_le_mul_of_nonneg_left (priced b p _ _) s.window.hp.le
  rw [BoundAt,lengthSeries]
  refine (sumCost _ _ _).trans ((sum_le_sum fun i _ => Radial.raise _ _ _ (f i)
    (mul_nonneg (amp_pos _).le p) 2).trans_eq ?_)
  simp [Axis]

theorem jacobian {z : ℝ} (p : 0 ≤ z) (k : z ≤ allowed s) :
    (∀ j : Free l M, BoundAt s j.val.1 (jacSeries W s z j) (priceJac s z)) ∧
    ∀ (u : Slot l M → ℝ) (h : ∀ j, |u j| ≤ 1),
      Complex.exp (∑ j, evaluate (unitPoint u h) (jacSeries W s z j)) =
        ↑(haarSin (offset W (s.σ*z) (wave u))) := by
  have e := pow_le_pow_left₀ (mul_nonneg (amp_pos s).le p) (Slice.room s k) 2
  have t (j : Free l M) := Radial.jac_bound _ _ _
    (show cost _ _ ≤ _ from length_est b p j) (by positivity) (by linarith)
  refine ⟨fun j => (t j).1,?_⟩
  intro u h
  rw [Complex.exp_sum,haarSin,Complex.ofReal_prod]
  exact prod_congr rfl fun j _ => (t j).2 _ _ (length_eval W s z u h j)

#print axioms jacobian

end Weighted

end YMCS.Level.PureGuard
