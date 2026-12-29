import AssembledScore

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
namespace ScoreRows
variable {F : Space2 l M → ℝ} (W : Form F)
variable {r α D : ℝ} (hr : 0 ≤ r)

open YMCS.AnalyticHistory
variable {β τ : ℝ} {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    (B : Branch l M β τ A) {σ t R K : ℝ}

open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
namespace Propagation
variable {ρ δ b E : ℝ} (h : 0 < r)

variable {η D₀ : ℝ} (P : Background l M) (U : Joint l M)
  (u : AngleSlot M → ℝ) (x : Slot l M → ℝ)
  (Y : Displacement l M)


variable (G : Dens (fine l M))

namespace Assembly
variable {c : ℝ} (L : Lift l M)

structure Budget (D : ℝ) (h : 0 < r) (R D₀ δ k : ℝ) : Prop where
  positive : 1 ≤ R
  low : pays h.le R P.low
  quad : ∀ x, cost (w loc h.le {Slice.corner l M x}) (P.quad x) ≤ R
  quadratic : ∀ x, Starts 2 (P.quad x)
  rest : jointPays (add_nonneg h.le h.le) k U
  cubic : ∀ x, Starts 3 (U x)
  linear : accepts h.le (δ/2) L
  angles : accepts h.le R P.angled
  bound : 0 < δ ∧ δ ≤ 1 ∧ loss l r δ ≤ 1/4
  multiplier : factor l r P.coefficient D ≤ D₀
  nonnegative : 0 ≤ k
  size : k ≤ R
  tiny : D₀*k ≤ 1/8

theorem first_price (e : r ≤ α) (g : Moment (anchor l M) (inverse W) α D)
    (a : Budget P U L D h R D₀ δ K) :
    Reference (assembleScore W P U) L D h R D₀ δ := by
  have f := extra_price W h P.coefficient e g a.nonnegative a.rest
  have i : jointPays h.le K U :=
    Conversion.reduce_rate (add_nonneg h.le h.le) h.le (by linarith) a.rest
  refine ⟨a.positive,a.low,a.quad,fun y => starts_iff.mp (a.quadratic y),?_,?_,?_,?_,
    a.linear,a.angles,a.bound,a.multiplier⟩
  · intro y
    have g₀ := dilate_cost (by norm_num : (0:ℝ)≤1/4) (by norm_num)
      (w (marks l M) h.le {Slice.corner l M y}) (U y) 0
    rw [Degrees.whole,pow_zero,one_mul] at g₀
    exact g₀.trans ((i y).trans a.size)
  · exact fun y => starts_iff.mp ((a.cubic y).radial (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num))
  · exact fun i => (f i).trans ((mul_le_mul_of_nonneg_right a.multiplier a.nonnegative).trans a.tiny)
  exact fun i => starts_iff.mp (force_order W U a.cubic i)

end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
