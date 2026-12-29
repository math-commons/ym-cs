import LoopTimeChargeKilled
/-!
# Pure contact states are nonzero and orthogonal to the vacuum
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
open scoped NNReal InnerProductSpace
open Grid (Data)
open History
open Polynomial
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (A : Model S E)

variable {I : Type} {G : Grid I} {f : Filter I} {k : ℕ} {t : ℝ≥0}

variable {i m : ℕ}

open Transfer
variable [f.NeBot]
variable (h : G.HasLimit f k S) (a : Winds G f i) (v : Tendsto G.beta f atTop)
include h a v

variable (e : Tendsto (lengthOverBeta G) f atTop)
include e

omit e v in
theorem nonzero (m : ℕ) : windVector A i m ≠ 0 := by
  have r := norm_floor A h a m
  intro y
  rw [y,norm_zero,zero_pow (by decide : 2 ≠ 0)] at r
  exact r.not_gt (by positivity)

theorem orthogonal_vacuum (l : 2*k < m) : ⟪A.vacuum,windVector A i m⟫_ℂ = 0 := by
  have t := A.flow.symm 1 A.vacuum (windVector A i m)
  rwa [A.fixed,killed A h a v e l zero_lt_one,inner_zero_right] at t

theorem zero_time_jump (l : 2*k < m) :
    ¬ContinuousAt (fun t => A.flow.T t (windVector A i m)) 0 := by
  rw [at_zero_iff]
  exact fun y => nonzero A h a m (no_contact _ y zero_lt_one (killed A h a v e l zero_lt_one))

end Charge

#print axioms Charge.nonzero
#print axioms Charge.orthogonal_vacuum
#print axioms Charge.zero_time_jump

end YMCS.Torus.WilsonLoop.Time
