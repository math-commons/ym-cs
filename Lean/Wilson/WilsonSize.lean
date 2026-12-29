import WilsonReps
/-!
# A depth-independent quadratic price in units of a terminal fraction
-/
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
noncomputable section
namespace YMCS.Torus.WilsonLoop.Marked.Ball.Selection
open YMCS.Descent YMCS.Torus.Vacuum
open Slice Slice.Continuation Combined Combined.Axial RegularCover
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

open Real
variable {l : ℕ+} {τ F D V a : ℝ} {k : ℤ} {M : Shape} {n : ℕ} {p : Setup l τ k}

open Forest.Repeated

variable {N : Shape} {γ K μ σ T T₀ T₁ T₂ x y z : ℝ}
  {Q : ℕ → (ℕ → Level) → Prop}

variable {G H : Shape} {m : ℕ+} {B : ℝ} {j : ℕ}
variable {A C E b d ρ : ℝ} {u : Comparison.Budget}

variable {D' C' : ℝ} {m₀ : ℕ}


variable {z₀ : ℕ → Level} {book : Ledger z₀} {i : ℕ}
  {v : Level} {I J : Laws v.grid} {T' : Profile v.grid}


open YMCS.Torus.ObservationGrid YMCS.Torus YMCS.Depth
open ScoreRows.Propagation.Assembly.Smoothing.MatrixData.RootGauge
open Stable
open Forest.Fold (roomier)
variable {ξ Z μ₁ H₁ r₀ t₀ : ℝ} {Y : Axis → Series Smoothing.Index}
    (ht : 0 < τ) (w₀ : WallDisk a Y) (z₁ : 0 ≤ Z)
    (space : StageRange l τ Z μ₁ a r₀ t₀) (x₀ : ξ ≤ 1/4)
    (h₁ : Offered l τ Z μ₁ H₁) {S : LadderScheme l τ k} {X : Companion}
    (f : X.ready S.setup.s₁ S.setup.s₂ S.setup.t a ξ r₀ t₀)
    (range : MarkedRange S X)


variable {B₀ H₂ β H₃ : ℝ}
    (room : Slot.Funds S.setup Z μ₁ H₂)
    (rt : rateOut S.setup.s₂ ≤ r₀)
    (env : Slot.Envelope S.setup.s₂ (rateOut S.setup.s₂) B₀
      (Slot.budget S.setup H₁ H₂))



variable {h : ℕ} {r η H₄ d₀ S₀ d₁ F₀ : ℝ} {bgt : Comparison.Budget}

open Slot.PairSum
variable {I₀ : ℕ} {d : ℕ+} {θ : ℝ}
    (w : WindowSetup S X ξ Z μ₁ H₁ H₂ η I₀ d)
    (m : CommonHistory S X M ξ Z μ₁ H₁ H₃ D β η n)


def sideRatio (l : ℕ+) (h n a : ℕ) := (a:ℝ) / (h * (l.val:ℝ)^n)

def areaCharge (l : ℕ+) (w L : ℝ) := (16*L*w*l.val)^2

lemma area_scale (l : ℕ+) (h n a : ℕ) (L w : ℝ) (u : 0 < n) :
    4*Slot.PairSum.variation (4*a) l w n (L/h) =
      2*areaCharge l w L * sideRatio l h n a ^ 2 := by
  have t : n-1+1=n := by omega
  have q : (l.val:ℝ)^n = (l.val:ℝ)^(n-1) * l.val := by rw [← pow_succ,t]
  unfold Slot.PairSum.variation Slot.reduced sideRatio areaCharge
  rw [q]
  push_cast
  by_cases ph : h=0
  · simp [ph]
  field_simp
  ring

lemma local_cost {ε E T : ℝ} (c : 0 ≤ ε) (s : ε ≤ 1)
    (p : Real.exp θ ≤ 1+ε) (k : E ≤ ε) (v : T ≤ ε) :
    4*(Real.exp θ-1)+(Real.exp θ+1)*(E+T) ≤ 10*ε := by
  have r : 0 ≤ Real.exp θ+1 := by positivity
  have j : Real.exp θ+1 ≤ 3 := by linarith only [s,p]
  have q := mul_le_mul_of_nonneg_left (add_le_add k v) r
  have g := q.trans (mul_le_mul_of_nonneg_right j (add_nonneg c c))
  linarith only [g,p]

#print axioms sideRatio
#print axioms areaCharge
#print axioms area_scale
#print axioms local_cost
end YMCS.Torus.WilsonLoop.Marked.Ball.Selection
