import LoopMarkedModelScalar
/-!
# Deterministic matrix tests represented by a true angle series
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
open ScoreRows.Propagation.Assembly Conversion
open YMCS.Marked.Analytic

structure Chart (N : Shape) (t b : ℝ) where
  value : Field N → SU
  one : value 1 = 1
  series : Two (Series (AngleSlot N))
  read : ∀ u : AngleSlot N → ℝ, ‖u‖ ≤ b → ∀ h : ∀ i, |u i| ≤ 1,
    MeanSeries.read (unitPoint u h) series = (value (expPoint t u)).val

namespace Chart
variable {N : Shape} (C E : Chart N t b)

def entryValue (i j : Color) (Y : Field N) :=
  (C.value Y).val i j - (1:Block) i j

def source (i j : Color) := (C.series - 1) i j
def centered (Y : Field N) := (C.value Y).val.trace / 2 - 1
def centerSeries := (1/2:ℝ) • (C.source 0 0 + C.source 1 1)

lemma entry_read (i j : Color) : FieldSeries t b (C.entryValue i j) (C.source i j) := by
  intro u hv h
  have k := congrFun (congrFun (C.read u hv h) i) j
  rw [source,Matrix.sub_apply,map_sub,entryValue]
  exact congrArg₂ (· - ·) k (by simp [Matrix.one_apply,apply_ite])

lemma trace_read : FieldSeries t b C.centered C.centerSeries := by
  intro u hv h
  rw [centerSeries,map_smul,map_add,C.entry_read _ _ _ hv h,C.entry_read _ _ _ hv h,
    Complex.real_smul,centered,Matrix.trace_fin_two,entryValue,entryValue,
    Matrix.one_apply_eq,Matrix.one_apply_eq]
  push_cast
  ring

lemma base (i j : Color) : C.entryValue i j 1 = 0 := by simp [entryValue,C.one]
lemma center_base : C.centered 1 = 0 := by simp [centered,C.one]

def product : Chart N t b where
  value := fun Y => C.value Y * E.value Y
  one := by simp [C.one,E.one]
  series := C.series * E.series
  read := by
    intro u h g
    rw [read_mul,C.read u h g,E.read u h g]
    rfl

def unit (N : Shape) (t b : ℝ) : Chart N t b where
  value := fun _ => 1
  one := rfl
  series := 1
  read := fun _ _ _ => read_one _

def inverse : Chart N t b where
  value := fun Y => (C.value Y)⁻¹
  one := by simp [C.one]
  series := C.series.adjugate
  read := by
    intro u hv h
    rw [inv_adjugate,← C.read u hv h]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [MeanSeries.read,Matrix.adjugate_fin_two]

#print axioms entry_read
#print axioms trace_read
#print axioms base
#print axioms center_base
#print axioms product
#print axioms unit
#print axioms inverse
end Chart
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
