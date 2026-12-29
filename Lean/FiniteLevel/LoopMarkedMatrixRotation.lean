import LoopMarkedMatrixFinite
/-!
# Every locally equivariant chart matrix supplies the required conditional probe
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball.Slot
open YMCS.Triple YMCS.Torus.Vacuum
open Cells Slice Slice.Continuation Comparison Prediction
open YMCS.MeanSeries YMCS.Ward.Path
open ScoreRows.Propagation ScoreRows.Propagation.Assembly.Moving
open YMCS.AbsoluteComposition YMCS.Occurrence YMCS.AbsoluteSeries
open YMCS.SpatialCost YMCS.Evaluation YMCS.RowSubstitution
open Stable
variable {l : ℕ+} {M : Shape} {β τ t b ε δ : ℝ} {A : Field (fine l M) → ℝ}
    {E : Branch l M β τ A}
    {m H : ℝ} {s : Scale l m H} {G : Field (fine l M) → ℂ}
    {O : First l M} (src : ExactFirst s E t b ε δ G O)
    {n : ℕ} {J : Type} {x : J → ℂ} (hx : disk x)
    {L : JointLift l M} {ξ : ℝ} {D : AngleSlot (fine l M) → Series (AngleSlot M)}
    {P : Assembly.Smoothing.MatrixData.Potential l M}
    (row : FixedRows s E t b ε δ ξ D P L) (hb : 0 < b)
    (W : CoreForm E t 0)
variable {s₀ : Scale l m H}
  {R K : ℝ} {A₀ : Field (fine l M) → ℝ} {E₀ : Branch l M β τ A₀}
  {W₀ : Comparison.Window l M} (mv : Move s₀ s R K t b ε δ E₀ E W₀)
open LatticePaths
namespace Chart
variable {N : Shape} (C B : Chart N t b)

def Rotates (C : Chart N t b) : Prop :=
  ∀ g : SU, ((∃ a, g = halfturn a) ∨ g = wheel) →
    ∀ u : AngleSlot N → ℝ, ‖u‖ ≤ b →
    C.value (rotate (fun _ => g) (expPoint t u)) =
      g * C.value (expPoint t u) * g⁻¹

lemma product_rotates (f : C.Rotates) (h : B.Rotates) : (C.product B).Rotates := by
  intro g a u hu
  simp only [product,f g a u hu,h g a u hu]
  group

lemma inverse_rotates (f : C.Rotates) : C.inverse.Rotates := by
  intro g a u hu
  simp only [inverse,f g a u hu]
  group

def word (t b : ℝ) (d : Leg N) : Chart N t b where
  value := d.hol
  one := d.hol_unit
  series := d.chart t
  read := fun u _ h => d.chart_read t u h

lemma word_rotates (d : Leg N) : (word t b d).Rotates := by
  intro g _ u _
  simp only [word,Leg.hol]
  rw [rotated_word]

variable (C₁ : Chart (fine l M) t b)

include src row hb W mv in
theorem probe_covariance (f : C₁.Rotates) :
    Covariant (δ/ε) (fun X => (C₁.value (displaced W ε X)).val) := by
  intro g a X h
  obtain ⟨u,y,k,_⟩ := actual_row src row hb W X h
  dsimp only
  rw [moved mv,← k,f g a u y]
  rfl

include src row hb W mv in
theorem probe_exists (f : C₁.Rotates) : ∃ U : Model l M ε δ, Fits W C₁ U := by
  have k := C₁.probe_covariance src row hb W mv f
  have d := by_colors (radius_positive src) (C₁.linear src row hb W) k (physical_disc src.source).1
  obtain ⟨U,_,g⟩ := C₁.chosen src row hb W k d
  exact ⟨U,g⟩

#print axioms product_rotates
#print axioms inverse_rotates
#print axioms word
#print axioms word_rotates
#print axioms probe_covariance
#print axioms probe_exists
end Chart
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
