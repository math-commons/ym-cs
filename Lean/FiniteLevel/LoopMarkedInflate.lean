import LoopMarkedOriginal

/-!
# Inserting the original matrix predictor under arbitrary external low alphabets
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball
open YMCS.Triple YMCS.Torus.Vacuum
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


def into (l : ℕ+) (e : AngleSlot M ↪ J) :
    ScoreRows.Letter l M ↪ Slot l M ⊕ J :=
  ⟨Sum.map id e,by
    rintro (i|i) (j|j) <;> simp [e.injective.eq_iff]⟩

def inflate (e : AngleSlot M ↪ J) (L : JointLift l M) :=
  fun i => rename (into l e) (L i)

include same₀ d₀ in
lemma Original.enlarged :
    UnitRows p hσ (locate ∘ AnalyticHistory.tail) (inflate e L) := by
  intro i
  refine le_trans ?_ (d₀.rows i)
  apply rename_price
  rintro (j|j)
  · rfl
  exact same₀ j

lemma inflated_at (e : AngleSlot M ↪ J) (L : JointLift l M)
    (y : Slot l M → ℝ) :
    rowAt (inflate e L) y x = rowAt L y (x ∘ e) := by
  funext i
  rw [rowAt,rowAt,inflate,rename_ev]
  congr 1
  funext j
  cases j <;> rfl

include d₀ hv he src in
lemma Original.shock_at (X : Modes l M)
    (hX : X ∈ Gibbs.box (Free l M) (δ/ε)) :
    rowAt (inflate e L) (highArgument (scaleHigh s) ε X) x =
      rc (kickPoint B s ρ ε X) := by
  rw [inflated_at,show x ∘ e = rc v from funext he]
  exact d₀.real v hv B ε X (high_unit src X hX)

#print axioms Original.enlarged
#print axioms inflated_at
#print axioms Original.shock_at
end YMCS.Torus.WilsonLoop.Marked.Ball
