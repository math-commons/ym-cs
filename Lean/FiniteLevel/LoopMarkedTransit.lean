import LoopMarkedEnvelopeMove
/-!
# Combining signed certificates with geometric and deterministic prices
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
open YMCS.Marked.XJ.Match.Compatible.LocalLift (SingleChart)
variable {s₀ : Scale l m H}
    {R₀ K₀ : ℝ} {A₀ : Field (fine l M) → ℝ} {E₀ : Vacuum.Branch l M β τ A₀}
    {W₀ : Comparison.Window l M} (mv : Move s₀ s R₀ K₀ t b ε δ E₀ E W₀)
    (stage : Stage M (fine l M) t b D)
    (adm : Slice.Admitted G) (step : PairedStep s E t b ε δ G L O)
    {C : Fin n → Chart (fine l M) t b} (coh : ∀ i, (C i).Rotates)
    (z : SingleChart t) (ht : 0 < t)
    {σ y ρ w₁ : ℝ} {hσ : 0 ≤ σ} {q : Fin n → Site (fine l M)}
variable {N : Shape} {I : Type} [Fintype I]
    {a c : I → Fin n → Color} {Φ : I → Series (Fin n) →L[ℝ] ℂ}
    {T K : I → Series (Var (fine l M) n)}
    {G₁ : Field (fine l M) → ℂ}
variable {ub : Fin n → Axis} {B : ℝ} (htau : 0 ≤ heat τ ε)
    (env : Envelope s σ B w₁) (multi : Multiplicity q ub B)
    (active : gain s δ * ε^2 ≤ 1) (cap : 8*ε ≤ δ)
    (cm : MatrixPrice l hσ q C w₁)
    (d : Quarter hσ D)
    (cert : CertifiedPair s E t b ε δ ξ G D (Hue.gaugeCopy P))

def pressure (s : Scale l m H) (δ ε w₁ : ℝ) := gain s δ * ε^2 * w₁

def Result (W₀ : Comparison.Window l M) (τ ε t b : ℝ)
    (G G₁ : Field (fine l M) → ℂ) (C : Fin n → Chart (fine l M) t b)
    (a c : I → Fin n → Color) (Φ : I → Series (Fin n) →L[ℝ] ℂ)
    (T K : I → Series (Var (fine l M) n))
    (D : AngleSlot (fine l M) → Series (AngleSlot M))
    (stage : Stage M (fine l M) t b D)
    (q : Fin n → Site (fine l M)) (hσ : 0 ≤ σ) (s : Scale l m H)
    (δ w₁ : ℝ) (U : Fin n → Model l M ε δ) (Z : I → Series (Var M n)) : Prop :=
  (∀ i, Calculated q (a i) (c i) U (Z i) hσ (price4 s δ (gain s δ) * ε^4 * w₁)) ∧
  Account l hσ (parents q) (pressure s δ ε w₁) (stage.pull ∘ C) a c
    (W₀.cut.applyK (heat τ ε) G) (W₀.cut.applyK (heat τ ε) G₁)
    Φ (fun i => carry D (T i) (Z i)) (fun i => credit D (K i) (Z i)) ∧
  ∀ v : AngleSlot M → ℝ, ‖v‖ ≤ b →
    W₀.cut.applyK (heat τ ε) G (expPoint t v) ≠ 0

include hb W mv z ht htau env multi active cap cm d cert in
theorem transit [NeZero n] [Nonempty I]
    (acc : Account l hσ q (pressure s δ ε w₁) C a c G G₁ Φ T K) :
    ∃ stage : Stage M (fine l M) t b D, stage.field = stationField E P t ∧
    ∃ (U : Fin n → Model l M ε δ) (Z : I → Series (Var M n)),
    (∀ i, Chart.Fits W (C i) (U i)) ∧
    Result W₀ τ ε t b G G₁ C a c Φ T K D stage q hσ s δ w₁ U Z := by
  obtain ⟨L,O,r,f,g⟩ := cert
  obtain ⟨S,e⟩ := station f hb mv r z ht
  have v := Envelope.fund hσ q env (physical_disc f.source).1 d cm multi active cap
  obtain ⟨U,Z,c,k,j⟩ := Account.advance f r hb W mv S g z ht v acc htau
  exact ⟨S,e,U,Z,c,k,j⟩

#print axioms transit
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

