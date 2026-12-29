import LoopTimeChargePlateau
import LoopTimeStatic
/-!
# Short stationary words give a common invariant subspace for unsmoothed insertions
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

namespace Reach
open CommonTime
variable {ι : Type} (B : ι → E →L[ℂ] E) (x : E) {r n : ℕ}

open Transfer
variable (D : Flow E)

def gates (D : Flow E) (B : ι → E →L[ℂ] E) (i : ι) : E →L[ℂ] E :=
  (D.T 1).comp (B i)

omit [CompleteSpace E] in
theorem witness [FiniteDimensional ℂ (static D)]
    (u : Function.Injective (D.T 1)) (p : x ≠ 0) (d : Module.finrank ℂ (static D) ≤ r)
    (h : ∀ w : List ι, w.length ≤ r → invariant D (act (gates D B) x w)) :
    ∃ V : Submodule ℂ E, x ∈ V ∧ V ≤ static D ∧ ∀ i y, y ∈ V → B i y ∈ V := by
  have z : sector (gates D B) x r ≤ static D := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w,a,rfl⟩
    exact (static_iff _ _).mpr (h w a)
  obtain ⟨n,l,e⟩ := stabilize _ _ p d z
  have v := (mono (gates D B) x l.le).trans z
  refine ⟨_,start _ _ n,v,fun i y hy => ?_⟩
  have g : D.T 1 (B i y) ∈ sector (gates D B) x n := by
    rw [e]
    exact next _ _ i hy
  have eq : D.T 1 (B i y) = B i y :=
    u ((static_iff _ _).mp (v g) 1)
  rwa [eq] at g

end Reach
end Charge

#print axioms Charge.Reach.witness

end YMCS.Torus.WilsonLoop.Time
