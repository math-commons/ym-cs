import JetGauge
/-!
# Joint scaling of a marked row and its retained background
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ray
open YMCS.Vertices YMCS.CountableRows YMCS.Torus.Vacuum
open Cells Slice Slice.Continuation YMCS.Ward.Path
open YMCS.AbsoluteSeries YMCS.SpatialCost YMCS.Evaluation
open Slice.BoundMarks (Live)
open YMCS.Degrees YMCS.Occurrence
variable {l : ℕ+} {M : Shape} {J : Type} {m H : ℝ}
    (s : Scale l m H) (ε : ℝ) (u : J → ℝ) (T : TwoFields.Mixed l M J) (X : Modes l M)

def lowOrder (a : Live l M J) := deg (TwoFields.low a.val)
def totalOrder (a : Live l M J) := order a + lowOrder a
def atLow (u : J → ℝ) : J → ℂ := fun i => (u i : ℂ)

def noFirst := ∀ a : Live l M J, TwoFields.low a.val = 0 → order a = 1 → entry a.val T = 0

theorem low_empty {a : Live l M J} (h : lowOrder a = 0) : TwoFields.low a.val = 0 := by
  have v := YMCS.Ward.Scalar.slots_sum (TwoFields.low a.val)
  rw [card_eq_zero.mp h,sum_empty] at v
  exact v.symm

theorem scaled_row (t : ℝ) (a : Live l M J) :
    coefficient s ε (atLow (t • u)) T X a =
      (t:ℂ)^lowOrder a * coefficient s ε (atLow u) T X a := by
  rw [coefficient,coefficient,TwoFields.combined,TwoFields.combined,TwoFields.both_power,TwoFields.both_power]
  unfold atLow lowOrder
  rw [value_scaled]
  ring

theorem joint_row (t : ℝ) (a : Live l M J) :
    coefficient s ε (atLow (t • u)) T (t • X) a =
      (t:ℂ)^totalOrder a * coefficient s ε (atLow u) T X a := by
  rw [power_scale,scaled_row,totalOrder,pow_add,mul_assoc]

theorem below_two (h : noFirst T) {a : Live l M J} (b : totalOrder a < 2) :
    coefficient s ε (atLow u) T X a = 0 := by
  have m : 1 ≤ order a := a.property
  unfold totalOrder at b
  rw [coefficient,h a (low_empty (by omega)) (by omega),mul_zero]

#print axioms joint_row
#print axioms below_two
end YMCS.Torus.WilsonLoop.Marked.Ray
end
