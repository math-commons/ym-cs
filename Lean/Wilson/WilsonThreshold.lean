import WilsonBoth
/-!
# Price constants and calibrated late range on one terminal grid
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


def response (p : Setup l τ k) :=
  Forest.Fold.responseCost p.C₃ p.r (p.t/2) p.s₂.r

def grading (p : Setup l τ k) (D : ℝ) := Forest.slope p.C 0 D

def offsetPrice (p : Setup l τ k) (H : ℝ) :=
  Real.log 8 + H + fixedPart (response p) (1/8) p.t₀

def unitPrice (p : Setup l τ k) (H : ℝ) := Real.exp (offsetPrice p H)

def lossRate (l : ℕ+) (η : ℝ) := Forest.rejectionRate l η / 4

lemma loss_positive (l : ℕ+) (u : 0 < η) : 0 < lossRate l η := by
  unfold lossRate Forest.rejectionRate
  positivity

def Tuned (p : Setup l τ k) (M : Shape) (D η β : ℝ) (q : Comparison.Budget) :=
  Tunable q l M (response p) (rateCost l p.C₂ p.C₃)
    (1/8) p.t₀ (grading p D) (Forest.rejectionRate l η) β

theorem late_tuning (p : Setup l τ k) (M : Shape) (hl : 2 ≤ l.val)
    (u : 0 < η) (pr : Forest.Prices p.c₀ D) :
    ∀ᶠ β : ℝ in atTop, ∃ q, Tuned p M D η β q := by
  have a : 0 < Forest.rejectionRate l η := by unfold Forest.rejectionRate; positivity
  have b : 0 ≤ grading p D := by
    have _ := pr.price
    have _ := p.cost
    unfold grading Forest.slope
    positivity
  exact tune_stop M hl a p.power b (Forest.Fold.price_nn p.p₃ p.r
    (p.t/2) p.s₂.disk.data.pos) (cost_pos l p.p₂ p.p₃).le
    (by norm_num : (0:ℝ) ≤ 1/8)

#print axioms offsetPrice
#print axioms loss_positive
#print axioms late_tuning
end YMCS.Torus.WilsonLoop.Marked.Ball.Selection
