import LoopMarkedFund
/-!
# One level of signed Wilson data for an arbitrary color contraction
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

def issue (C : Fin n → Chart N t b) (a c : I → Fin n → Color)
    (T K : I → Series (Var N n)) := fun i => bundle C (a i) (c i) (T i) (K i)

structure Account (l : ℕ+) (hσ : 0 ≤ σ) (q : Fin n → Site N) (r : ℝ)
    (C : Fin n → Chart N t b) (a c : I → Fin n → Color)
    (G G₁ : Field N → ℂ) (Φ : I → Series (Fin n) →L[ℝ] ℂ)
    (T K : I → Series (Var N n)) : Prop where
  input : RepresentsDensity t b G G₁ Φ (issue C a c T K)
  respects : ∀ i, Respects (Φ i)
  rotation : ∀ i, (C i).Rotates
  mixed : ∀ i, MixedPrice l hσ q (T i) r
  credits : ∀ i, Bare (K i)

theorem open_account (l : ℕ+) {G : Field N → ℂ} (adm : Slice.Admitted G)
    (C : Contour N) (q : Fin C.word.length → Site N) (hσ : 0 ≤ σ)
    {r : ℝ} (g : 0 ≤ r) (u : b ≤ 1) :
    Account l hσ q r (ColourPath.cells t b C) ColourPath.left ColourPath.right
      G (ColourPath.mark C G) ColourPath.close 0 0 := by
  refine ⟨ColourPath.starts C adm u,ColourPath.close_respects,
    ColourPath.cells_rotate C,?_,?_⟩
  · intro i
    refine ⟨⟨cut_blank _,cut_blank _⟩,fun j => ?_⟩
    simp only [Pi.zero_apply,touch,cut_blank,sub_zero,zeroCost]
    exact g
  exact fun _ => cut_blank _

#print axioms Account
#print axioms open_account
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

