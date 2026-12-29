import LoopMarkedStillAngle

/-!
# Equality as stationary angle series, including the zero term
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball.Stable
open YMCS.Triple YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Germ
open scoped ContDiff
variable {r : ℝ} (hr : 0 < r)
variable {ι : Type} [Fintype ι]
open Cells Slice Slice.Continuation Comparison
open YMCS.MeanSeries YMCS.Ward.Path
variable {l : ℕ+} {M : Shape} {β τ t b ε δ : ℝ} {A : Field (fine l M) → ℝ}
    {E : Branch l M β τ A}
variable {m H m₀ H₀ R K : ℝ} {s₀ s : Scale l m H}
    {A₀ : Field (fine l M) → ℝ} {E₀ : Branch l M β τ A₀} {W₀ : Comparison.Window l M}
    (mv : Move s₀ s R K t b ε δ E₀ E W₀)
variable {G : Field (fine l M) → ℂ} (adm : Slice.Admitted G)
open Prediction

open LatticePaths
variable (W : CoreForm E t 0)
open ScoreRows.Propagation.Assembly.Moving
open YMCS.AbsoluteComposition YMCS.Occurrence YMCS.Marked.Analytic
variable {L : JointLift l M} (src : ExactSource s E t b ε δ G)
    (hrd : ReadsLift s E t b ε δ L) (hb : 0 < b)
    {C : Contour (fine l M)} {F : Series (AngleSlot (fine l M))}
    (f : FieldSeries t b C.value F)
open YMCS.AbsoluteSeries YMCS.SpatialCost YMCS.Evaluation
variable {n : ℕ} (P : Fin n → TwoFields.Mixed l M (AngleSlot M))
    (O : First l M)
variable {σ : ℝ} (hσ : 0 ≤ σ) (rt : σ ≤ rateOut s)
    (q : Fin n → Site (fine l M)) (o : Site (fine l M))
    (ok : ∀ i, incident (TwoFields.corners l M) P q hσ i ≤ quota s / 2)
variable (same : s.r = s₀.r)
variable {J : Type} {U : TwoFields.Mixed l M J} {φ ψ₀ : Modes l M → ℂ}
variable {ψ : Field (fine l M) → ℂ}
variable {N : Shape}

variable (R₀ : J → Prop) (x : J → ℂ) (hx : disk x) (Y : Series J)

variable {d : ℕ} {A₁ : Fin n → TwoFields.Mixed l M J}
    {v : AngleSlot M → ℝ} (B : CoreForm E t v) (hv : ‖v‖ ≤ b)
    (e : AngleSlot M ↪ J) (he : ∀ i, x (e i) = v i) (clear : ∀ i, ¬ R₀ (e i))

variable (p : J → Point (fine l M) 1) (same₀ : ∀ i, p (e i) = TwoFields.corners l M i)
    (a₀ : ∀ i, incident p A₁ q hσ i ≤ quota s / 2)
open YMCS.RowSubstitution

open ScoreRows ScoreRows.Propagation ScoreRows.Propagation.Assembly Conversion
variable {ρ : ℝ} (d₀ : Original s E t b ρ hσ L)
   (read : FieldSeries (rawRadius s ρ) 1 ψ F)

open YMCS.Descent YMCS.Descent.Chart YMCS.Descent.Stokes YMCS.Descent.First
open ScoreRows.Propagation.Assembly.Smoothing
open YMCS.SeriesGradient
open YMCS.Marked.XJ.Match.Compatible.LocalLift

open Assembly.Smoothing.MatrixData
variable {P₀ : Potential l M} {D₀ : AnglesAt l M}
  (f₀ : Chart.Follows E₀ P₀ (t/2) D₀)

variable {a ξ : ℝ} {A₁ : Axis → Series Smoothing.Index}
  (w₀ : WallDisk a A₁)
variable (v₀ : StableWindow s hσ P₀ D₀ a t ρ ξ)


lemma low_input {z : ScoreRows.Letter l M → ℝ} (hz : ‖z‖ ≤ b) :
    ‖z ∘ Sum.inr‖ ≤ b := by
  exact (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans hz)).mpr
    (fun i => (norm_le_pi_norm z (Sum.inr i)).trans hz)

lemma split_input (z : ScoreRows.Letter l M → ℝ) :
    TwoFields.combined (z ∘ Sum.inl) (rc (z ∘ Sum.inr)) = rc z := by
  funext j
  cases j <;> rfl

include mv d₀ f₀ w₀ v₀ hb

lemma switched_zero (i : AngleSlot (fine l M)) :
    AbsoluteSeries.entry 0 (switchedRows s P₀ D₀ t ρ a L A₁ i) = 0 := by
  have x := still_read mv hσ d₀ f₀ w₀ v₀ 0 (by simpa using hb.le) i
  have e : TwoFields.combined (0:Slot l M → ℝ) (rc (0:Row M)) =
      rc (0:ScoreRows.Letter l M → ℝ) := by
    funext j
    cases j <;> rfl
  rw [e,deterministic_zero f₀,Pi.zero_apply,Complex.ofReal_zero] at x
  rw [← read_zero _ (unit_box (by simp))]
  exact x

theorem frozen_series (i : AngleSlot (fine l M)) :
    still (switchedRows s P₀ D₀ t ρ a L A₁ i) = raised l (D₀ i) := by
  apply Degrees.germ_ext
  filter_upwards [Metric.closedBall_mem_nhds (0:ScoreRows.Letter l M → ℝ) hb] with z hz h
  have m := low_input (show ‖z‖ ≤ b by simpa using hz)
  let u := z ∘ Sum.inr
  let y := z ∘ Sum.inl
  have vt := m.trans_lt d₀.room
  have hv₁ : Propagation.Box u := unit_box vt.le
  have hy : Propagation.Box y := fun j => h (Sum.inl j)
  have s₁ := still_value (switchedRows s P₀ D₀ t ρ a L A₁ i) y (rc u) hy
    (fun j => by simpa [rc] using hv₁ j)
  change ev (TwoFields.combined y (rc u)) _ = ev (TwoFields.combined 0 (rc u)) _ at s₁
  change ev (rc z) _ = ev (rc z) _
  rw [← split_input z]
  change ev (TwoFields.combined y (rc u)) _ = ev (TwoFields.combined y (rc u)) _
  rw [s₁,still_read mv hσ d₀ f₀ w₀ v₀ u m,raise_eval _ _ _ hv₁,
    stationary_real f₀ u vt]

#print axioms low_input
#print axioms split_input
#print axioms switched_zero
#print axioms frozen_series
end YMCS.Torus.WilsonLoop.Marked.Ball.Stable
