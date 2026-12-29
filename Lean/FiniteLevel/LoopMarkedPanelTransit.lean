import LoopMarkedPanelState
/-!
# Actual signed transit for the repeated-entry alphabet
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
variable {ub : Fin n → Axis} {B : ℝ} (htau : 0 ≤ heat τ ε)
    (env : Envelope s σ B w₁) (multi : Multiplicity q ub B)
    (active : gain s δ * ε^2 ≤ 1) (cap : 8*ε ≤ δ)
    (cm : MatrixPrice l hσ q C w₁)
    (d : Quarter hσ D)
    (cert : CertifiedPair s E t b ε δ ξ G D (Hue.gaugeCopy P))


namespace Panel
open Ink (slot)
variable {n₀ : ℕ} {d₀ : ℕ+} (e : Fin n ≃ Fin (4*n₀) × Fin d₀.val) (p : Rule n₀)
    (V : Fin n₀ → Chart (fine l M) t b)
    {G₁ : Field (fine l M) → ℂ} {T K : Series (Var (fine l M) n)}
    (cv : MatrixPrice l hσ q (sheets e V) w₁)


def Signed (s : Scale l m H) (E : Branch l M β τ A) (t b ε δ ξ : ℝ)
    (G : Field (fine l M) → ℂ)
    (D : AngleSlot (fine l M) → Series (AngleSlot M))
    (P : Assembly.Smoothing.MatrixData.Potential l M)
    (A₀ : Series (Var (fine l M) n)) (A₁ : Series (Var M n)) : Prop :=
  ∃ L : JointLift l M, ∃ O : First l M,
    FixedRows s E t b ε δ ξ D (Hue.gaugeCopy P) L ∧ ExactFirst s E t b ε δ G O ∧
      PairedStep s E t b ε δ G L O ∧ Push s E t b ε δ G L A₀ A₁

include hb W mv z ht htau env multi active cap cv d cert in
theorem Ledger.transit [NeZero n]
    (acc : Ledger e p l hσ q (pressure s δ ε w₁) V G G₁ T K) :
    ∃ stage : Stage M (fine l M) t b D, stage.field = stationField E P t ∧
    ∃ (U : Fin n → Model l M ε δ) (Z : Series (Var M n)),
    (∀ i, Chart.Fits W (V (slot (labels e) i)) (U i)) ∧
    ev 0 Z = 0 ∧
    Signed s E t b ε δ ξ G D P
      (bundle (sheets e V) (Ink.left (labels e)) (Ink.right (labels e)) T K)
      (bundle (sheets e (stage.pull ∘ V)) (Ink.left (labels e)) (Ink.right (labels e))
        (carry D T Z) (credit D K Z)) ∧
    (∀ i, cost (leaves hσ q i) (touch (Slot.labels M i) Z) ≤ price2 s δ * ε^2 * w₁) ∧
    Calculated q (Ink.left (labels e)) (Ink.right (labels e)) U Z hσ (price4 s δ (gain s δ) * ε^4 * w₁) ∧
    Ledger e p l hσ (parents q) (pressure s δ ε w₁) (stage.pull ∘ V)
      (W₀.cut.applyK (heat τ ε) G) (W₀.cut.applyK (heat τ ε) G₁)
      (carry D T Z) (credit D K Z) ∧
    ∀ v : AngleSlot M → ℝ, ‖v‖ ≤ b → W₀.cut.applyK (heat τ ε) G (expPoint t v) ≠ 0 := by
  obtain ⟨L,O,r,f,g⟩ := cert
  obtain ⟨S,e₁⟩ := station f hb mv r z ht
  have v := Envelope.fund hσ q env (physical_disc f.source).1 d cv multi active cap
  obtain ⟨U,k,h⟩ := normalized_move f r hb W mv S acc.account.input.1 g
    acc.account.rotation z ht v
  obtain ⟨Z,zero,p,c,w,a⟩ := h (Ink.left (labels e)) (Ink.right (labels e)) T (acc.account.mixed ())
  obtain ⟨b₀,y⟩ := a K (acc.account.credits ())
  have u := RepresentsDensity.advance f r mv (fun _ : Unit => y) acc.account.respects
    acc.account.input htau
  exact ⟨S,e₁,U,Z,k,zero,⟨L,O,r,f,g,y⟩,p,w,⟨⟨u.1,acc.account.respects,
    fun i => S.rotates (sheets e V i) (acc.account.rotation i),fun _ => c,fun _ => b₀⟩,
    credit_zero hb S z ht acc.center zero⟩,u.2⟩

#print axioms Signed
#print axioms Ledger.transit
end Panel
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

