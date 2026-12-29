import TailTuning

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

variable {D₀ : ℝ}

abbrev Displacement (l : ℕ+) (M : Shape) := Slot l M → OutputSeries M

structure Background (l : ℕ+) (M : Shape) where
  low : Dens M
  quad : Site M → Series (Slot l M)
  rest : Joint l M
  force : Expansion l M
  angled : Lift l M
  coefficient : ℝ

variable (P : Background l M)


def half (M : Shape) := extRows M (1/2)
def baseValue (Z : Displacement l M) (x : Site M) :=
  polynomial (P.low x) (P.quad x) (P.rest x) Z (half M)

variable {U : Joint l M}
structure Controlled (D : ℝ) (h : 0 < r) (C D₀ ρ : ℝ) : Prop where
  source : Rows loc (marks l M) h.le (C*ρ) P.force
  quadratic : ∀ x, cost (w loc h.le {Slice.corner l M x}) (P.quad x) ≤ C
  remainder : jointPays h.le (C*ρ) P.rest
  lift : ∃ δ, 0 < δ ∧ δ ≤ 1 ∧ loss l r δ ≤ 1/4 ∧ accepts h.le δ P.angled
  base : ∀ Z : Displacement l M, Rows loc (rawMark l M) h.le (2*(C*ρ)) Z →
    ClassicalTail.Stationary P.force (half M) Z →
    pays h.le (C*ρ^3) (fun x => fromDegree 5 (baseValue P Z x))
  multiplier : factor l r P.coefficient D ≤ D₀

def newTail (U : Joint l M) (X : Displacement l M) : Dens M :=
  fun x => fromDegree 5 (output (P.low x) (P.quad x) (P.rest x) (reduced U x) X (half M))

lemma extra_cost (g : Moment (anchor l M) (inverse W) α D) (e : r ≤ α)
    (c : Controlled P D h R D₀ ρ)
    (s : Ready R D₀ K ρ) (b : jointPays (add_nonneg h.le h.le) (K*ρ^3/4) U) :
    Rows loc (marks l M) h.le (D₀*(K*ρ^3)) (extra W P.coefficient U) := by
  have q : 0 ≤ K := by linarith [s.initial,s.base]
  have z := s.positive
  have y := extra_price W h P.coefficient e g (by positivity) b
  intro i
  exact (y i).trans (mul_le_mul c.multiplier (by nlinarith [show 0 ≤ K*ρ^3 by positivity])
    (by positivity) s.charge)

end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
