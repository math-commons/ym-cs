import LoopTimeChargeScalarWords
/-!
# Exactly one propagating dimension in the pure level-zero winding theory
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
variable [f.NeBot] (h : G.HasLimit f 0 S) (a : OnlyWinds G f) (v : Cubic G)
include h a v

theorem vacuum_only (x : Active A) :
    ∃ c : ℂ, c • Transfer.project A.flow A.vacuum = x := by
  let D := Submodule.span ℂ {Transfer.project A.flow A.vacuum}
  have c := D.closed_of_finiteDimensional.preimage (Transfer.project A.flow).continuous
  have q : Submodule.span ℂ (Set.range A.run) ≤ D.comap (Transfer.project A.flow).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w,rfl⟩
    exact scalar_run A h a v w
  have y : Transfer.project A.flow (x:E) ∈ D :=
    closure_minimal q c (A.cyclic (x:E))
  rw [project_self] at y
  exact Submodule.mem_span_singleton.mp y

theorem one_active_dimension : Module.finrank ℂ (Active A) = 1 := by
  apply (finrank_eq_one_iff_of_nonzero' (Transfer.project A.flow A.vacuum) ?_).mpr
  · exact vacuum_only A h a v
  intro z
  have y := project_mem A.flow (invariant_mem _ A.fixed)
  rw [z,Submodule.coe_zero] at y
  have b := A.vacuum_unit
  rw [← y,norm_zero] at b
  exact zero_ne_one b

theorem active_static (t : ℝ≥0) (x : Active A) : A.flow.T t x = (x:E) := by
  obtain ⟨c,rfl⟩ := vacuum_only A h a v x
  rw [Submodule.coe_smul,map_smul,project_mem _ (invariant_mem _ A.fixed),A.fixed]

end Charge

#print axioms Charge.vacuum_only
#print axioms Charge.one_active_dimension
#print axioms Charge.active_static

end YMCS.Torus.WilsonLoop.Time
