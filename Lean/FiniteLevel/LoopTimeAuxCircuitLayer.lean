import LoopTimeAuxRealizes
/-!
# Vertical line traces realized by bounded transverse probes
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

namespace Aux
open YMCS.TimeCycle
variable [DecidableEq I] [DecidableEq J] {n : ℕ}

open Plane YMCS.TimeCycle
open scoped Kronecker
variable {n : ℕ}

variable (e : (N 2).val = n+1)

lemma signal_bound (x : Base N) (U : Field N) : ‖signal e x U‖ ≤ 3 := by
  have q := char_bound 1 (winding e x U)
  rw [char_one,norm_div] at q
  norm_num at q
  exact (norm_add_le _ _).trans (by rw [norm_one]; linarith)

def circuitLayer (x : Base N) : Layer N 0 where
  atSite := Plane.join x 0
  fn U := signal e x U / 3
  cont := (((winding_cont e x).subtype_val.matrix_trace).add continuous_const).div_const _
  bound U := by
    rw [norm_div,div_le_iff₀ (by norm_num : 0 < ‖(3 : ℂ)‖)]
    simpa using signal_bound e x U
  depends U V h := by
    have q : Tracks e U V x := fun t => h (Plane.point e (x,t)) 2 rfl (by decide)
    rw [signal,signal,winding,winding,loop_eq e 1 q]

lemma circuit_eval (L : List (Base N)) (U : Field N) :
    (3 : ℂ)^L.length * Layer.eval (L.map (circuitLayer e)) U = circuits e L U := by
  induction L with
  | nil => simp [circuits]
  | cons x xs ih =>
    rw [List.map_cons,Layer.cons,List.length_cons,pow_succ]
    change _ * (signal e x U / 3 * _) = signal e x U * circuits e xs U
    rw [← ih]
    ring

end Aux
end Charge

#print axioms Charge.Aux.signal_bound
#print axioms Charge.Aux.circuit_eval

end YMCS.Torus.WilsonLoop.Time
