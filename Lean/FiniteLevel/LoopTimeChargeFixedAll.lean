import LoopTimeChargeInvariantRuns
/-!
# Stationarity through the stationary rank forces a static winding limit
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

theorem fixed_all (i : ℕ) {r : ℕ} [FiniteDimensional ℂ (static (reduced A.flow))]
    (d : Module.finrank ℂ (static (reduced A.flow)) ≤ r)
    (q : ∀ w : List (Fin (2*k)), w.length ≤ r →
      CommonTime.invariant (reduced A.flow) (wordState A i w)) :
    ∀ y, CommonTime.invariant (reduced A.flow) y := by
  obtain ⟨V,z,s,u⟩ := Reach.witness (letter A (k:=k) i) (ground A) _
    (Transfer.injective A.flow zero_lt_one) (ground_live A) d q
  let D := static (reduced A.flow)
  have c := (static_closed (reduced A.flow)).preimage (Transfer.project A.flow).continuous
  have p : Submodule.span ℂ (Set.range A.run) ≤ D.comap (Transfer.project A.flow).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w,rfl⟩
    exact s (invariant_runs A h a v i V z s u w 0)
  intro y
  have b : Transfer.project A.flow (y:E) ∈ D := closure_minimal p c (A.cyclic (y:E))
  rw [project_self] at b
  exact (static_iff _ _).mp b

end Charge

#print axioms Charge.fixed_all

end YMCS.Torus.WilsonLoop.Time
