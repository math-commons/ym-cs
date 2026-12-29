import LoopTimeChargeInsert
/-!
# Exact finite-level lower response at the physical lattice action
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

open Plane
open Vacuum.Forest.Coupling
variable {n j k m : ℕ} {β : ℝ}

variable (e : (N 2).val = n+1)

lemma gain (d : NoSelf N) (p : 0 ≤ β) (k m : ℕ) {x y : Base N} (a : x ≠ y)
    {t : ℝ} (v : 0 ≤ t) :
    Real.exp (((m:ℝ)-2*k)*(n+1)*t) * (inserted e β k (chargedPair x y m)).re ≤
      (response e β k (chargedPair x y m) x t).re := by
  rw [← response_zero e β k (chargedPair x y m) x]
  have h := response_limit e d p k (pair_pos x y m).cont x
  exact le_of_tendsto_of_tendsto
    ((Complex.continuous_re.continuousAt.tendsto.comp (h 0)).const_mul _)
    (Complex.continuous_re.continuousAt.tendsto.comp (h t))
    (Eventually.of_forall fun j => (poly_gain e d p j k m a v).2)

end Charge

#print axioms Charge.gain

end YMCS.Torus.WilsonLoop.Time
