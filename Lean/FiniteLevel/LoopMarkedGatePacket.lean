import LoopMarkedGateTest

/-!
# Exact signed transfer with a tag in the target and arbitrary inherited background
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

variable (g : GateTest s ε δ R₀ x A₁ U φ ψ₀ d)
include g

lemma GateTest.identical (h : 0 < δ/ε) (z : ℝ) (hz : |z| ≤ 1) :
    biased s A₁ E t G ε δ (gate R₀ z x) B =ᵐ[product (Free l M) (δ/ε)]
      biased s A₁ E t G ε δ x B := by
  refine (Gibbs.cube (I:=Free l M) (volume : Measure T) h).full.mono ?_
  intro X hX
  rw [biased,biased,g.inherited z hz X hX]

lemma GateTest.twisted (h : 0 < δ/ε) (z : ℝ) (hz : |z| ≤ 1) :
    partition (δ/ε) (twist (biased s A₁ E t G ε δ (gate R₀ z x) B)
      (fun X => BoundMarks.value s ε X (gate R₀ z x) U) 1) =
      transfer (δ/ε) (biased s A₁ E t G ε δ x B) φ z := by
  refine integral_congr_ae ((Gibbs.cube (I:=Free l M) (volume : Measure T) h).full.mono ?_)
  intro X hX
  rw [twist,twist,one_mul,g.target z hz X hX,biased,biased,g.inherited z hz X hX]

include src hx hv he clear

theorem GateTest.read (known : ReadsLeading s E e t b G ε δ A₁ U d Y)
    (z : ℝ) (hz : |z| ≤ 1) :
    let D := biased s A₁ E t G ε δ x B
    partition (δ/ε) D ≠ 0 ∧
    (z:ℂ) * partition (δ/ε) ψ₀ + ev (gate R₀ z x) Y = logTilt (δ/ε) D φ z := by
  have a := div_pos (physical_disc src).2.1 (physical_disc src).1
  have c (i) : gate R₀ z x (e i) = v i := by simp [gate,clear,he]
  obtain ⟨nz,_,k⟩ := known (gate R₀ z x) (gate_disk R₀ x hx hz)
    (fun X hX => (g.leading src R₀ x hx z hz X hX).1) v hv c B
  have y : partition (δ/ε) (biased s A₁ E t G ε δ (gate R₀ z x) B) =
      partition (δ/ε) (biased s A₁ E t G ε δ x B) :=
    integral_congr_ae (g.identical R₀ x B a z hz)
  rw [y] at nz
  rw [y,g.twisted R₀ x B a z hz,g.main src R₀ x hx z hz] at k
  exact ⟨nz,k⟩

theorem GateTest.response (known : ReadsLeading s E e t b G ε δ A₁ U d Y) :
    let D := biased s A₁ E t G ε δ x B
    partition (δ/ε) D ≠ 0 ∧
    ev x (singleHit R₀ Y) = Marked.response (δ/ε) D φ - partition (δ/ε) ψ₀ := by
  have k := g.read src R₀ x hx Y B hv e he clear known
  have nz := (k 0 (by simp)).1
  exact ⟨nz,gate_response R₀ x hx Y nz g.cont g.bounded (fun z h => (k z h).2)⟩

#print axioms GateTest.identical
#print axioms GateTest.twisted
#print axioms GateTest.read
#print axioms GateTest.response
end YMCS.Torus.WilsonLoop.Marked.Ball
