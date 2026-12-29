import LoopTimeChargeLateChange
/-!
# A strict norm deficit for the fundamental on every active state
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
variable [f.NeBot] (h : G.HasLimit f k S) (a : OnlyWinds G f) (v : Cubic G)
include h a v

theorem fundamental_deficit (i : ℕ) (x : Transfer.support A.flow) :
    ‖(x:E)‖^2 ≤ 2 * ((k:ℝ)+2)^2 * (‖(x:E)‖^2 - ‖A.M i x‖^2) := by
  obtain ⟨R,u,b⟩ := unitary_real A i
  have d := pow_le_pow_left₀ (norm_nonneg _) (increment (pow_mem u 2) (x:E) (k+2)) 2
  rw [← pow_mul,show 2*(k+2) = (2*k+2)+2 by omega,
      late_change A h a v b u (by omega),mul_pow,first_change A b u] at d
  push_cast at d
  linarith

theorem fundamental_compression (i : ℕ) (x : Transfer.support A.flow) :
    ‖compress A.flow (A.M i) x‖^2 ≤
      (1 - 1/(2 * ((k:ℝ)+2)^2)) * ‖x‖^2 := by
  rw [compress_apply]
  refine (pow_le_pow_left₀ (norm_nonneg _) (project_short _ _) 2).trans ?_
  have q := fundamental_deficit A h a v i x
  rw [sub_mul,one_mul,div_mul_eq_mul_div,one_mul,le_sub_comm,div_le_iff₀ (by positivity)]
  rw [mul_comm]
  exact q

end Charge

#print axioms Charge.fundamental_deficit
#print axioms Charge.fundamental_compression

end YMCS.Torus.WilsonLoop.Time
