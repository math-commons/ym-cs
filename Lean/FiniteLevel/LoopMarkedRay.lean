import LoopMarkedPairMove

/-!
# Rescaling a mixed high series on the true radial line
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
    (s : Scale l m H) (ε : ℝ) (x : J → ℂ) (T : TwoFields.Mixed l M J) (X : Modes l M)

def order (a : Live l M J) := deg (TwoFields.high a.val)

def coefficient (a : Live l M J) : ℂ :=
  power (TwoFields.combined (highArgument (scaleHigh s) ε X) x) a.val * entry a.val T

def term (d : ℕ) (z : ℝ) (a : Live l M J) :=
  if d ≤ order a then (z:ℂ)^(order a - d) * coefficient s ε x T X a else 0

def tail (d : ℕ) (z : ℝ) := ∑' a, term s ε x T X d z a

lemma power_scale (z : ℝ) (a : Live l M J) :
    coefficient s ε x T (z • X) a = (z:ℂ)^order a * coefficient s ε x T X a := by
  have h : highArgument (scaleHigh s) ε (z • X) =
      z • highArgument (scaleHigh s) ε X := by
    funext i
    simp [highArgument]
    ring
  rw [coefficient,h,coefficient,TwoFields.combined,TwoFields.combined,TwoFields.both_power,
    TwoFields.both_power,value_scaled,order]
  ring

lemma eval (z : ℝ) :
    BoundMarks.value s ε (z • X) x T = (z:ℂ) * tail s ε x T X 1 z := by
  rw [tail,← tsum_mul_left]
  refine tsum_congr fun a => ?_
  change coefficient s ε x T (z • X) a = _
  have h : 1 ≤ order a := a.property
  rw [power_scale,term,if_pos h,← mul_assoc,← pow_succ',Nat.sub_add_cancel h]

lemma split_atom (d : ℕ) (z : ℝ) (a : Live l M J) :
    term s ε x T X d z a =
      (if order a = d then coefficient s ε x T X a else 0) +
        (z:ℂ)*term s ε x T X (d+1) z a := by
  rcases lt_trichotomy (order a) d with h|h|h
  · simp [term,h.not_ge,h.ne,show ¬ d+1 ≤ order a by omega]
  · simp [term,h]
  rw [term,term,if_pos h.le,if_neg h.ne',if_pos (show d+1 ≤ order a from h),zero_add,← mul_assoc,← pow_succ',
    show order a-(d+1)+1 = order a-d by omega]

#print axioms power_scale
#print axioms eval
#print axioms split_atom
end YMCS.Torus.WilsonLoop.Marked.Ray

