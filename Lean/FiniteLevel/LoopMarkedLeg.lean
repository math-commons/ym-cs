import LoopMarkedRawTest

/-!
# Absolute chart series of an arbitrary open transporter in the physical frame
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


structure Leg (N : Shape) where
  base : Site N
  path : List Dir

namespace Leg
open scoped Matrix.Norms.Operator
variable (D : Leg N)

def hol (Y : Field N) := (links Y).along D.base D.path
def leg (Y : Field N) : Block := (D.hol Y).val - 1
def centered (Y : Field N) := (D.hol Y).val.trace / 2 - 1
def element (i j : Color) (Y : Field N) := D.leg Y i j

def chart (t : ℝ) :=
  word (fromAngles (fun e => MeanSeries.generator (placement N e) (t/2))) D.base D.path

def price (t : ℝ) := Real.exp (2*t*D.path.length) - 1
def minus (t : ℝ) (i j : Color) := (D.chart t - 1) i j
def centerSeries (t : ℝ) := -MeanSeries.quadratic (D.chart t)

lemma hol_unit : D.hol 1 = 1 := along_identity _ _

lemma element_unit (i j : Color) : D.element i j 1 = 0 := by simp [element,leg,hol_unit]
lemma center_unit : D.centered 1 = 0 := by simp [centered,hol_unit]

lemma element_cont (i j : Color) : Continuous (D.element i j) := by
  exact ((along_continuous _ _).subtype_val.matrix_elem i j).sub continuous_const

lemma center_cont : Continuous D.centered :=
  ((along_continuous _ _).subtype_val.matrix_trace.div_const _).sub continuous_const

lemma element_bound (i j : Color) (Y : Field N) : ‖D.element i j Y‖ ≤ 2 := by
  have h : ‖(1:Block) i j‖ ≤ 1 := by rw [Matrix.one_apply]; split <;> simp
  unfold element leg
  rw [Matrix.sub_apply]
  exact (norm_sub_le _ _).trans ((add_le_add (entry_le (D.hol Y).property _ _) h).trans
    (by norm_num))

lemma center_bound (Y : Field N) : ‖D.centered Y‖ ≤ 2 := by
  have v : ‖(D.hol Y).val.trace / 2‖ ≤ 1 := by
    rw [norm_div,Matrix.trace_fin_two,Complex.norm_ofNat,
      div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
    refine (norm_add_le _ _).trans ?_
    linarith only [entry_le (D.hol Y).property 0 0,entry_le (D.hol Y).property 1 1]
  exact (norm_sub_le _ _).trans ((add_le_add v norm_one.le).trans (by norm_num))

lemma minus_price (h : 0 ≤ t) (i j : Color) : ‖D.minus t i j‖ ≤ D.price t :=
  (op_entry _ _ _).trans (word_price h D.base D.path)

lemma center_price (h : 0 ≤ t) : ‖D.centerSeries t‖ ≤ (D.price t)^2 := by
  rw [centerSeries,norm_neg]
  exact quadratic_bound (fun i j => D.minus_price h i j)

#print axioms hol_unit
#print axioms element_cont
#print axioms center_cont
#print axioms element_bound
#print axioms center_bound
#print axioms minus_price
#print axioms center_price
end Leg
end YMCS.Torus.WilsonLoop.Marked.Ball
