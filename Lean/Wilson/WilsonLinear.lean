import WilsonAngle
/-!
# Small energy representatives with angular size inverse in the terminal side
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


open scoped Matrix.Norms.L2Operator

def logBall (K r : ℝ) :=
    ∀ V : SU, dist V 1 < r →
      Angular.put (Angular.angle V) = V ∧ ‖Angular.angle V‖ ≤ K * dist V 1

theorem linear_inscribed {K q t : ℝ} (h : logBall K r) (k : 0 < K) (p : 0 < t)
    (s : q ≤ r) (y : 0 < q) : Inscribed t (K*q/(t/2)) q := by
  intro N U e
  have z : ∀ i, dist (U i) 1 < q := fun i => by rw [← deq]; exact e i
  let u := fun i : AngleSlot N => Angular.angle (U i.1) i.2 / (t/2)
  refine ⟨u,(pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_,?_⟩
  · intro i
    unfold u
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (half_pos p)]
    refine div_le_div_of_nonneg_right ?_ (half_pos p).le
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ _).trans ((h _ ((z i.1).trans_le s)).2.trans
      (mul_le_mul_of_nonneg_left (z i.1).le k.le))
  funext i
  have g : atField (t/2) u i = Angular.angle (U i) := by
    ext j
    exact mul_div_cancel₀ (Angular.angle (U i) j) (half_pos p).ne'
  change U i = Angular.put (atField (t/2) u i)
  rw [g,(h _ ((z i).trans_le s)).1]

def coldBand (h : ℕ) (L₀ : ℝ) := (L₀ / (h:ℝ)^2)^2 / 4

lemma band_fits {L₀ : ℝ} (k : 0 < h) (g : 0 < L₀) :
    (h:ℝ)^2 * √(2*(2*coldBand h L₀)) ≤ L₀ := by
  rw [coldBand,show 2*(2*((L₀/(h:ℝ)^2)^2 / 4)) = (L₀ / (h:ℝ)^2)^2 by ring,
    Real.sqrt_sq (by positivity)]
  exact le_of_eq (by field_simp)

#print axioms linear_inscribed
#print axioms coldBand
#print axioms band_fits
end YMCS.Torus.WilsonLoop.Marked.Ball.Selection
