import LoopMarkedLegRead

/-!
# True scalar and tensor initial sectors of arbitrary open Wilson slots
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
variable {U : TwoFields.Mixed l M (AngleSlot M)} {φ J : Modes l M → ℂ}
variable {ψ : Field (fine l M) → ℂ}
variable {N : Shape}

namespace Leg
open scoped Matrix.Norms.Operator
variable (D V : Leg (fine l M))
variable (i j a c : Color)


def row : Map (Free l M) := wordRow W D.base D.path

def tangentAt (ε : ℝ) (X : Modes l M) := Colour.lie (ε • D.row W X)

def second (ε : ℝ) (X : Modes l M) := -(D.tangentAt W ε X).det / 2

def traceLead (ε δ : ℝ) :=
  -(((ε^2)*factor (δ/ε)*(3*pairing (D.row W) (D.row W)) : ℝ) : ℂ) / 2

def tensorLead (ε δ : ℝ) (i j a c : Color) :=
  ((ε^2 * factor (δ/ε) * pairing (D.row W) (V.row W) : ℝ) : ℂ) * casimir i j a c

include mv W

theorem leg_jet :
    HasRow ε (fun X => D.hol (displaced W ε X)) (D.row W) :=
  word_jet mv W D.base D.path

lemma linear_limit (X : Modes l M) :
    Tendsto (fun z : ℝ => D.element i j (displaced W ε (z • X)) / (z:ℂ))
      (𝓝[≠] 0) (𝓝 (D.tangentAt W ε X i j)) := by
  obtain ⟨h,k⟩ := (leg_jet mv W D).jet X
  refine (k i j).tendsto_slope_zero.congr' (Eventually.of_forall fun z => ?_)
  simp only [zero_add,h,Complex.real_smul,Complex.ofReal_inv,element,leg,Matrix.sub_apply]
  ring

lemma second_limit (X : Modes l M) :
    Tendsto (fun z : ℝ => D.centered (displaced W ε (z • X)) / (z:ℂ)^2)
      (𝓝[≠] 0) (𝓝 (D.second W ε X)) :=
  Ray.second (g:=fun z => D.hol (displaced W ε (z • X))) ((leg_jet mv W D).jet X)

lemma pair_limit (X : Modes l M) :
    Tendsto (fun z : ℝ => D.pair V i j a c (displaced W ε (z • X)) / (z:ℂ)^2)
      (𝓝[≠] 0) (𝓝 (D.tangentAt W ε X i j * V.tangentAt W ε X a c / 2)) := by
  have h := ((linear_limit mv W D i j X).mul (linear_limit mv W V a c X)).div_const 2
  refine h.congr' (Eventually.of_forall fun z => ?_)
  simp only [pair,div_mul_div_comm,pow_two]
  ring

lemma second_mean (h : 0 < δ/ε) : partition (δ/ε) (D.second W ε) = D.traceLead W ε δ := by
  unfold partition second tangentAt traceLead
  rw [← determinant _ (leg_jet mv W D).turns h,integral_div,integral_neg]
  rfl

lemma pair_mean (h : 0 < δ/ε) :
    partition (δ/ε) (fun X => D.tangentAt W ε X i j * V.tangentAt W ε X a c / 2) =
      D.tensorLead W V ε δ i j a c / 2 := by
  rw [partition,integral_div]
  exact congrArg (· / 2) ((leg_jet mv W D).integrated (leg_jet mv W V) h i j a c)

#print axioms leg_jet
#print axioms linear_limit
#print axioms second_limit
#print axioms pair_limit
#print axioms second_mean
#print axioms pair_mean
end Leg
end YMCS.Torus.WilsonLoop.Marked.Ball
