import LoopMarkedWitnessRead

/-!
# A radial test for the exact signed mean needs no external tags in the input data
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


structure Observed (s : Scale l m H) (ε δ : ℝ) (x : J → ℂ)
    (U : TwoFields.Mixed l M J) (φ ψ₀ : Modes l M → ℂ) (d : ℕ) : Prop where
  bounded : ∀ X, ‖φ X‖ ≤ 2
  cont : Continuous φ
  radial : ∀ X, Tendsto (fun z : ℝ => φ (z • X) / (z:ℂ)^d) (𝓝[≠] 0) (𝓝 (ψ₀ X))
  target : ∀ X ∈ Gibbs.box (Free l M) (δ/ε), BoundMarks.value s ε X x U = φ X

def Sees (s : Scale l m H) (E : Branch l M β τ A) (e : AngleSlot M ↪ J)
    (t b : ℝ) (G : Field (fine l M) → ℂ) (ε δ : ℝ)
    (A₁ : Fin n → TwoFields.Mixed l M J) (U : TwoFields.Mixed l M J)
    (d : ℕ) (Y : Series J) : Prop :=
  ∀ x : J → ℂ, disk x → ∀ v : AngleSlot M → ℝ, ‖v‖ ≤ b → (∀ i, x (e i) = v i) →
    ∀ B : CoreForm E t v, ∀ φ ψ₀ : Modes l M → ℂ,
    Observed s ε δ x U φ ψ₀ d →
      let D := biased s A₁ E t G ε δ x B
      partition (δ/ε) D ≠ 0 ∧
      ev x Y = response (δ/ε) D φ - partition (δ/ε) ψ₀

lemma fresh_at_one : gate (selected J) 1 (extendOne x) = extendOne x := by
  funext j
  simp [gate]

include src hx

lemma agree_at_one (A₂ : Fin n → TwoFields.Mixed l M J) (X : Modes l M)
    (hX : X ∈ Gibbs.box (Free l M) (δ/ε)) :
    all_values s (fun j => taggedOnly (A₂ j)) ε (extendOne x) X = all_values s A₂ ε x X := by
  simpa only [Complex.ofReal_one,fresh_at_one] using
    inherited_value src x hx A₂ X hX 1 (by simp)

lemma Observed.gate (A₂ : Fin n → TwoFields.Mixed l M J)
    (t₀ : Observed s ε δ x U φ ψ₀ d) :
    GateTest s ε δ (selected J) (extendOne x) (fun j => taggedOnly (A₂ j)) (witness U)
      φ ψ₀ d := by
  refine ⟨t₀.bounded,t₀.cont,t₀.radial,?_,?_⟩
  · intro z hz X hX
    rw [inherited_value src x hx A₂ X hX z hz,agree_at_one src x hx A₂ X hX]
  intro z hz X hX
  rw [witness_value src x hx U X hX z hz,t₀.target X hX]

lemma witness_ae (A₂ : Fin n → TwoFields.Mixed l M J) :
    biased s (fun j => taggedOnly (A₂ j)) E t G ε δ (extendOne x) B
      =ᵐ[product (Free l M) (δ/ε)] biased s A₂ E t G ε δ x B := by
  have a := div_pos (physical_disc src).2.1 (physical_disc src).1
  refine (Gibbs.cube (I:=Free l M) (volume : Measure T) a).full.mono ?_
  intro X hX
  rw [biased,biased,agree_at_one src x hx A₂ X hX]

#print axioms fresh_at_one
#print axioms agree_at_one
#print axioms Observed.gate
#print axioms witness_ae
end YMCS.Torus.WilsonLoop.Marked.Ball
