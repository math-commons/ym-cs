import LoopMarkedContraction
/-!
# Exact transition of a gauge-invariant contraction of matrix entries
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
open scoped YMCS.AbsoluteSeries
open ScoreRows.Propagation ScoreRows.Propagation.Assembly Conversion
variable {R K T : Series (Var (fine l M) n)} {Z Y : Series (Var M n)}
    (C : Fin n → Chart (fine l M) t b) (a c : Fin n → Color)
variable {s₀ : Scale l m H}
  {R₀ K₀ : ℝ} {A₀ : Field (fine l M) → ℝ} {E₀ : Vacuum.Branch l M β τ A₀}
  {W₀ : Comparison.Window l M} (mv : Move s₀ s R₀ K₀ t b ε δ E₀ E W₀)
  {G₁ : Field (fine l M) → ℂ} {F : Series (Fin n) →L[ℝ] ℂ}
variable {I : Type} [Fintype I] {Φ : I → Series (Fin n) →L[ℝ] ℂ}
    {T₀ : I → Series (Var (fine l M) n)} {Y₀ : I → Series (Var M n)}
    (push : ∀ i, Push s E t b ε δ G L (T₀ i) (Y₀ i)) (lin : ∀ i, Respects (Φ i))
variable (z : RepresentsDensity t b G G₁ Φ T₀)
include z row push lin src in
theorem RepresentsDensity.identity [Nonempty I]
    {v : AngleSlot M → ℝ} (hv : ‖v‖ ≤ b) (B : CoreForm E t v) :
    partition (δ/ε) (signedPacket B G₁ ε (δ/ε)) =
      partition (δ/ε) (signedPacket B G ε (δ/ε)) * contractAt Φ Y₀ (rc v) := by
  have nz := (push (Classical.arbitrary I) v hv B).1
  rw [mul_comm,← div_eq_iff nz,contract_mean push lin hv B]
  unfold partition chartLaw TiltProduct.law cubeLaw
  rw [← integral_div]
  apply integral_congr_ae
  filter_upwards [(Gibbs.cube (I:=Free l M) (volume : Measure Colour.Triple)
    (radius_positive src)).full] with X hX
  rw [RepresentsDensity.packet row z hv B X hX,div_mul_eq_mul_div]

include z row push lin src mv in
theorem RepresentsDensity.advance [Nonempty I] (h : 0 ≤ heat τ ε) :
    RepresentsDensity t b (W₀.cut.applyK (heat τ ε) G)
      (W₀.cut.applyK (heat τ ε) G₁) Φ Y₀ ∧
    ∀ v : AngleSlot M → ℝ, ‖v‖ ≤ b →
      W₀.cut.applyK (heat τ ε) G (expPoint t v) ≠ 0 := by
  have j (v : AngleSlot M → ℝ) (hv : ‖v‖ ≤ b) :
      W₀.cut.applyK (heat τ ε) G₁ (expPoint t v) =
        W₀.cut.applyK (heat τ ε) G (expPoint t v) * contractAt Φ Y₀ (rc v) ∧
      W₀.cut.applyK (heat τ ε) G (expPoint t v) ≠ 0 := by
    obtain ⟨B⟩ := mv.returns.forms v hv
    have g := mv.returns.cut v hv B
    have y := (physical_disc src.source).1
    have r := radius_positive src
    rw [kernel_cut B g.1 y r z.2.1,kernel_cut B g.1 y r z.1]
    exact ⟨RepresentsDensity.identity src row push lin z hv B,
      (push (Classical.arbitrary I) v hv B).1⟩
  exact ⟨⟨W₀.closed z.1 h,W₀.closed z.2.1 h,fun v hv => (j v hv).1⟩,
    fun v hv => (j v hv).2⟩

#print axioms RepresentsDensity.identity
#print axioms RepresentsDensity.advance
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

