import DualCharge
import DualSum
import SourceMonomial

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.TwoFields
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {J : Type}

open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.Degrees YMCS.RootCount
open MeasureTheory YMCS.Vertices YMCS.PatchLaw YMCS.Occurrence
variable {m H C : ℝ} (s : Scale l m H) (q : J → Point (fine l M) 1)
variable (G : Source l M J) {P : Parameters}

def external (a : Letter l M J) := low a.val.2
def factors (u : J → ℂ) := TaylorLog.decorate external u (rebate s q)

lemma actual_term (a : Letter l M J) (X : Modes l M)
    (hx : ∀ i, ‖X i‖ ≤ P.δ/P.t) (u : J → ℂ) :
    factors s q u a * (input s q G).term P X a =
      addend G P.t (combined (atSource s P X) u) a.val := by
  have e (i : Free l M) : Input.clip P (X i) = X i := if_pos (hx i)
  have n : (pay s q a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  simp only [factors,TaylorLog.decorate,external,rebate,Input.term,e,input,coeffAt,
    Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_pow,Complex.ofReal_prod]
  rw [addend,combined,both_power]
  erw [slot_product (high a.val.2) X,atSource,value_scaled]
  have b := actual_powers (R := scaleHigh s) P.tp (relations (dropLow a)).1
    (Occurrence.power (fun i : Slot l M => (X i.1 i.2:ℂ)) (high a.val.2))
    (entry a.val.2 (G a.val.1))
  have t := congrArg (fun z => Occurrence.power u (low a.val.2) * z) b
  simp only [dropLow] at t ⊢
  have k (x y z : ℂ) : x * (pay s q a:ℂ)⁻¹ * (y * ((pay s q a:ℂ) * z)) =
      x * (y*z) := by field_simp
  rw [k]
  linear_combination t

end
end YMCS.Torus.Vacuum.Slice.TwoFields
