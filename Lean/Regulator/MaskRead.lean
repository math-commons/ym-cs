import MaskBasis
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
noncomputable section
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
open Comparison Comparison.Window
open MeasureTheory Angular
open Forest (Profile LawIndex component)
open Propagation.Assembly.Moving.Sequence (Level Prefix Coupled Sub)
open YMCS.Ward YMCS.Vertices
open Propagation.Assembly.Moving.Sequence
open Retained
open Forest (Tall count)
namespace Combined.Axial
open Real
variable {l : ℕ+} {τ F D V a : ℝ} {k : ℤ} {M : Shape} {n : ℕ} {p : Setup l τ k}

open Forest.Repeated
namespace RegularCover

variable {N : Shape} {γ K μ σ T T₀ T₁ T₂ x y z : ℝ}
  {Q : ℕ → (ℕ → Level) → Prop}

variable {G H : Shape} {m : ℕ+} {B : ℝ} {j : ℕ}
variable {A C E b d ρ : ℝ} {u : Comparison.Budget}

variable {D' C' : ℝ} {m₀ : ℕ}

/-- One choice at each actual stopping grid, independent of the other
rectangle and of their common cover. The fallback is never used in the
range specified by ValidAt. -/
def selected (p : Setup l τ k) (γ D D' A d F : ℝ) (M : Shape) (n : ℕ) : Laws M :=
  if h : ∃ J, DataAt p γ D D' A d M F n J then h.choose else Laws.start M F k

lemma ValidAt.selected_data (valid : ValidAt p γ D D' A V d a σ F)
    (v : WindowSize a V F M) (n : ℕ) :
    DataAt p γ D D' A d M F n (selected p γ D D' A d F M n) := by
  have e := (valid.2.2 M v).2 n
  rw [selected,dif_pos e]
  exact e.choose_spec

def amount (p : Setup l τ k) (γ D D' A d F : ℝ) (M : Shape) (n : ℕ) :=
  removed l k F n (selected p γ D D' A d F M n)
def capZ (p : Setup l τ k) (γ D D' A d F : ℝ) (M : Shape) (n : ℕ) :=
  reducedZ p (selected p γ D D' A d F M n)

lemma ValidAt.pair_price (valid : ValidAt p γ D D' A V d a σ F)
    (r : Along p (p.dataAt γ D)) (x : WindowSize a V F M) (y : WindowSize a V F N) (n : ℕ) :
    |(rawLog l k M F n + log ‖amount p γ D D' A d F M n‖) -
      count M/count N * (rawLog l k N F n + log ‖amount p γ D D' A d F N n‖)| ≤
        count M * (2*exp (-(σ*F))) := by
  have f := zero_lt_one.trans_le (p.large.trans valid.1)
  have i := valid.selected_data x n
  have j := valid.selected_data y n
  rw [amount,amount,i.raw f,j.raw f]
  exact CenterWindow.common valid.2.1 r valid.1 x.1 y.1 i.1 j.1

lemma ValidAt.restored (valid : ValidAt p γ D D' A V d a σ F)
    (x : WindowSize a V F M) (n : ℕ) :
    ‖1-amount p γ D D' A d F M n * capZ p γ D D' A d F M n‖ ≤ 2*exp (-(d/8*F)) ∧
      ‖amount p γ D D' A d F M n‖ ≤ chargeAt p D' A F M :=
  (valid.selected_data x n).cap

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
