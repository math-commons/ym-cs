import LoopMarkedPanelUnpack
/-!
# Physical slots of a gauge-invariant multi-trace measurement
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

open scoped Matrix.Norms.L2Operator
open Matrix
namespace Panel
open Ink
variable {m n : ℕ}
variable {r : ℕ} {N M : Shape}


open LatticePaths
structure Family (N : Shape) (n : ℕ) where
  x : Fin n → Site N
  dir : Fin n → Dir
  rule : Rule n

variable (V : Family N n) (W : Family N m) (G : Field N → ℂ)

def Family.origin (i : Fin n) := (edge (V.x i) (V.dir i)).1
def Family.linear (t b : ℝ) (i : Fin n) :=
  Chart.word t b (bond (V.x i) (V.dir i))
def Family.matrix (U : Field N) (i : Fin n) := ((bond (V.x i) (V.dir i)).hol U).val
def Family.fn (U : Field N) := V.rule.fn (V.matrix U)
def Family.mark (U : Field N) := G U * V.fn U
def Family.valid := ∀ G, Slice.Admitted G → Slice.Admitted (V.mark G)

lemma Family.bound (U : Field N) : ‖V.fn U‖ ≤ 1 :=
  V.rule.unit _ (fun _ => (unit_norm _).le)

lemma Family.rotates (t b : ℝ) (i : Fin n) : (V.linear t b i).Rotates :=
  Chart.word_rotates _

def single (C : Contour N) : Family N C.word.length :=
  ⟨ColourPath.startSite C, ColourPath.direction C, ordinary _⟩

theorem single_fn (C : Contour N) (U : Field N) : (single C).fn U = C.value U :=
  ColourPath.cells_loop (t:=0) (b:=0) C U

theorem single_valid (C : Contour N) : (single C).valid := by
  intro G adm
  have x : (single C).mark G = ColourPath.mark C G := by
    funext U
    rw [Family.mark,single_fn,ColourPath.mark]
  rw [x]
  exact (ColourPath.starts (t:=0) C adm (le_refl 1)).2.1

#print axioms Family.bound
#print axioms Family.rotates
#print axioms single_fn
#print axioms single_valid
end Panel
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

