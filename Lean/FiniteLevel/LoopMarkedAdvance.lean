import LoopMarkedAccount
/-!
# A common shift of all matrix sums and a simultaneous conditional second-order description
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

variable (fund : Funded s δ ε y ρ hσ q C D w₁)
    (acc : Account l hσ q (y*w₁) C a c G G₁ Φ T K)

include src row hb W mv stage step z ht fund acc in
theorem Account.advance [NeZero n] [Nonempty I] (heat₀ : 0 ≤ heat τ ε) :
    ∃ (U : Fin n → Model l M ε δ) (Z : I → Series (Var M n)),
      (∀ i, Chart.Fits W (C i) (U i)) ∧
      (∀ i, Calculated q (a i) (c i) U (Z i) hσ (price4 s δ ρ * ε^4 * w₁)) ∧
      Account l hσ (parents q) (y*w₁) (stage.pull ∘ C) a c
        (W₀.cut.applyK (heat τ ε) G) (W₀.cut.applyK (heat τ ε) G₁)
        Φ (fun i => carry D (T i) (Z i)) (fun i => credit D (K i) (Z i)) ∧
      ∀ v : AngleSlot M → ℝ, ‖v‖ ≤ b →
        W₀.cut.applyK (heat τ ε) G (expPoint t v) ≠ 0 := by
  obtain ⟨U,k,w⟩ := one_move src row hb W mv stage acc.input.1 step acc.rotation z ht fund
  choose Z mixed charge b₁ using fun i => w (a i) (c i) (T i) (acc.mixed i)
  have g := RepresentsDensity.advance src row mv
    (fun i => (b₁ i (K i) (acc.credits i)).2) acc.respects acc.input heat₀
  exact ⟨U,Z,k,charge,⟨g.1,acc.respects,fun i => stage.rotates (C i) (acc.rotation i),
    mixed,fun i => (b₁ i (K i) (acc.credits i)).1⟩,g.2⟩

#print axioms Account.advance
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

