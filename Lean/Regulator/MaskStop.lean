import MaskGrid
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

variable {ι : Type*} {L : Filter ι} {s : ι → ℝ} {depth : ι → ℕ} {h : ℕ}

def fullAt (l : ℕ+) (k : ℤ) (M : Shape) (s : ι → ℝ) (depth : ι → ℕ) :=
  fun i => rawLog l k M (s i) (depth i)

def fixedAt (p : Setup l τ k) (γ D D' A d : ℝ) (M : Shape)
    (s : ι → ℝ) (depth : ι → ℕ) (h : ℕ) :=
  fun i => capZ p γ D D' A d (s i*l.val^h) (inputGrid l h M) (depth i-h)

def scalarAt (p : Setup l τ k) (γ D D' A d : ℝ) (M : Shape)
    (s : ι → ℝ) (depth : ι → ℕ) (h : ℕ) :=
  fun i => amount p γ D D' A d (s i*l.val^h) (inputGrid l h M) (depth i-h)

lemma restore_fixed {ε : ℝ} (q : 0 < B) (u : Tendsto s L (𝓝 B))
    (valid : ∀ᶠ i in L, ValidAt p γ D D' A V d a σ (s i*l.val^h))
    (size : ∀ᶠ i in L, WindowSize a V (s i) M)
    (error : ∀ᶠ i in L, 2*exp (-(d/8*(s i*l.val^h))) ≤ ε) (depth : ι → ℕ) :
    ∃ W : ℝ, ∀ᶠ i in L,
      ‖1-scalarAt p γ D D' A d M s depth h i * fixedAt p γ D D' A d M s depth h i‖ ≤ ε ∧
      ‖scalarAt p γ D D' A d M s depth h i‖ * 1 ≤ W := by
  have t := charge_limit p (inputGrid l h M) D' A (by positivity : 0 < B*l.val^h)
    (u.mul_const _)
  refine ⟨chargeAt p D' A (B*l.val^h) (inputGrid l h M) + 1,?_⟩
  filter_upwards [valid,size,error,t.eventually (gt_mem_nhds (lt_add_one _))]
    with i v x e w
  have y := v.restored (input_window_at l h x) (depth i-h)
  rw [mul_one]
  exact ⟨y.1.trans e,y.2.trans w.le⟩

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
