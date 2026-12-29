import LoopMarkedNaturalJet
import AnalyticExponential

/-!
# Linear response of an individual actual link with whitening and tree constraints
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


open YMCS.HighForm
variable (W : CoreForm E t 0)

def unscaled (i : Free l M) : Map (Free l M) where
  toFun X := Slice.offset W 1 X i
  map_add' X Y := by simp [Slice.offset]
  map_smul' c X := by simp [Slice.offset]

def edgeRow (e : Site (fine l M) × Axis) : Map (Free l M) :=
  if h : Slice.marked l M e then 0 else unscaled W ⟨e,h⟩

lemma link_value (e : Site (fine l M) × Axis) (X : Modes l M) :
    displaced W ε X e = Colour.move (ε • edgeRow W e X) := by
  have z : E.center (expPoint t 0) = 1 := by rw [exp_zero,center_one]
  rw [displaced,displace,congrFun z e,edgeRow]
  split
  · simp [Colour.move_zero]
  simp [unscaled,Slice.offset]

include mv

lemma unscaled_natural (i : Free l M) : natural (unscaled W i) := by
  intro g X
  let u := E.center (expPoint t 0)
  have p := previous mv g
  have k : ∀ W' : Form (Slice.bare l M τ (normalizedAction β A)
      (rotate (fun _ => g) (expPoint t (0:AngleSlot M → ℝ))) (rotate (fun _ => g) u)),
      Slice.offset W' 1 (act g X) =
        change l M (fun _ => g) (Slice.offset W 1 X) :=
    fun W' => offset_pair W W' p 1 X
  have k₁ : rotate (fun _ => g) (expPoint t (0:AngleSlot M → ℝ)) = expPoint t 0 := by
    rw [exp_zero,fixed_constant]
  have k₂ : rotate (fun _ => g) u = u := by
    unfold u
    rw [exp_zero,center_one,fixed_constant]
  rw [k₁,k₂] at k
  exact congrArg (fun y : Space2 l M => y i) (k W)

theorem edge_jet (e : Site (fine l M) × Axis) :
    HasRow ε (fun X => displaced W ε X e) (edgeRow W e) := by
  constructor
  · rw [edgeRow]
    split
    · intro g X
      simp
    exact unscaled_natural mv W _
  intro X
  simp_rw [link_value,map_smul,smul_comm ε]
  exact Colour.move_jet _

#print axioms link_value
#print axioms unscaled_natural
#print axioms edge_jet
end YMCS.Torus.WilsonLoop.Marked.Ball

