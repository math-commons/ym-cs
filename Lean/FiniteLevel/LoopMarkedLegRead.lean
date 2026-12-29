import LoopMarkedLeg

/-!
# Evaluation identities for all matrix entries and arbitrary tensor pairs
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

variable (D V : Leg N)

lemma chart_read (t : ℝ) (x : AngleSlot N → ℝ) (hx : ∀ i, |x i| ≤ 1) :
    read (unitPoint x hx) (D.chart t) = (D.hol (expPoint t x)).val := by
  have a : expPoint t x = linksOf (angles (placement N) (t/2) x) := rfl
  rw [chart,read_word (reads (X:=fun e => MeanSeries.generator (placement N e) (t/2))
    (a:=angles (placement N) (t/2) x) (fun e => gen_eval x hx _ _)),a]
  rfl

lemma center_read (t : ℝ) :
    FieldSeries t 1 D.centered (D.centerSeries t) := by
  intro x _ hx
  have y := Ray.traced (D.hol (expPoint t x))
  rw [centerSeries,map_neg,read_quadratic _ (D.chart_read t x hx)]
  exact y.symm

lemma minus_read (t : ℝ) (i j : Color) :
    FieldSeries t 1 (D.element i j) (D.minus t i j) := by
  intro x _ hx
  rw [minus,Matrix.sub_apply,map_sub,element,leg,Matrix.sub_apply]
  have h := congrFun (congrFun (D.chart_read t x hx) i) j
  exact congrArg₂ (· - ·) h (by simp [Matrix.one_apply,apply_ite])

def pair (i j k u : Color) (Y : Field N) := D.element i j Y * V.element k u Y / 2
def paired (t : ℝ) (i j k u : Color) :=
  (1/2:ℝ) • (D.minus t i j * V.minus t k u)

lemma pair_unit (i j k u : Color) : D.pair V i j k u 1 = 0 := by simp [pair,element_unit]

lemma pair_bound (i j k u : Color) (Y : Field N) : ‖D.pair V i j k u Y‖ ≤ 2 := by
  rw [pair,norm_div,Complex.norm_ofNat]
  refine div_le_of_le_mul₀ (by norm_num) (by norm_num) ?_
  exact (norm_mul_le _ _).trans (mul_le_mul (D.element_bound i j Y)
    (V.element_bound k u Y) (norm_nonneg _) (by norm_num))

lemma pair_cont (i j k u : Color) : Continuous (D.pair V i j k u) :=
  ((D.element_cont i j).mul (V.element_cont k u)).div_const 2

lemma pair_read (t : ℝ) (i j k u : Color) :
    FieldSeries t 1 (D.pair V i j k u) (D.paired V t i j k u) := by
  intro x h hx
  rw [paired,map_smul,map_mul,D.minus_read t i j x h hx,V.minus_read t k u x h hx,
    pair,Complex.real_smul]
  push_cast
  ring

lemma pair_price (h : 0 ≤ t) (i j k u : Color) :
    ‖D.paired V t i j k u‖ ≤ (1/2)*(D.price t * V.price t) := by
  rw [paired,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  exact mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans (mul_le_mul
    (D.minus_price h i j) (V.minus_price h k u) (norm_nonneg _)
    ((norm_nonneg _).trans (D.minus_price h i j)))) (by positivity)

#print axioms chart_read
#print axioms center_read
#print axioms minus_read
#print axioms pair_unit
#print axioms pair_bound
#print axioms pair_cont
#print axioms pair_read
#print axioms pair_price
end Leg
end YMCS.Torus.WilsonLoop.Marked.Ball
