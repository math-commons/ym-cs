import LoopMarkedPulseFloor

/-!
# The signed crossing number of a path tests its actual one-color row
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
variable {m H m₀ H₀ R K : ℝ} {s₀ s : Scale l m₀ H₀}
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


variable (i : Free l M)

def flow (x : Site (fine l M)) : List Dir → ℤ
  | [] => 0
  | (a,false)::p => (if i.val = (x,a) then 1 else 0) +
    flow (x + d (fine l M) a) p
  | (a,true)::p => -(if i.val = (x - d (fine l M) a,a) then 1 else 0) +
    flow (x + -d (fine l M) a) p

variable {X : Modes l M} (e : Angular.whiten W 1 X = pulse i 0)

include e

lemma edge_flow (j : Site (fine l M) × Axis) :
    edgeRow W j X 0 = ((if i.val = j then 1 else 0 : ℤ) : ℝ) := by
  unfold edgeRow
  split
  · rename_i m
    have y : i.val ≠ j := fun h => i.property (h.symm ▸ m)
    simp [y]
  · rename_i m
    change Angular.whiten W 1 X ⟨j,m⟩ 0 = _
    rw [e,pulse]
    by_cases y : i.val = j
    · have w : i = ⟨j,m⟩ := Subtype.ext y
      simp [w,unit]
    · have a : i ≠ ⟨j,m⟩ := fun u => y (congrArg Subtype.val u)
      simp [y,a]

theorem word_flow (x : Site (fine l M)) (p : List Dir) :
    wordRow W x p X 0 = flow i x p := by
  induction p generalizing x with
  | nil => simp [flow,wordRow]
  | cons b p ih =>
    rcases b with ⟨a,c⟩
    cases c <;> simp [flow,wordRow,edge_flow W i e,ih]

omit e
include mv W

theorem flow_square (C : Contour (fine l M)) (h : Controls m H W) :
    (flow i C.point C.word : ℝ)^2 ≤ varianceOf W C * H := by
  obtain ⟨Y,f⟩ := excitation W i
  have b := excitation_energy W Y f h
  have w := energy_response _ (loop_jet mv W C).turns Y
  rw [loopRow,word_flow W i f] at w
  exact w.trans (mul_le_mul_of_nonneg_left b (variance_nonneg W C))

theorem flow_floor (C : Contour (fine l M)) (h : Controls m H W)
    (on : flow i C.point C.word ≠ 0) :
    1 ≤ varianceOf W C * H := by
  have z : (1:ℤ) ≤ flow i C.point C.word ^ 2 := by
    have g := sq_pos_of_ne_zero on
    omega
  exact (show (1:ℝ) ≤ (flow i C.point C.word : ℝ)^2 by exact_mod_cast z).trans
    (flow_square mv W i C h)

#print axioms edge_flow
#print axioms word_flow
#print axioms flow_square
#print axioms flow_floor
end YMCS.Torus.WilsonLoop.Marked.Ball
