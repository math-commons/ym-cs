import LoopTimeChargeProbeUpper
/-!
# Positive-type row insertions retain the full exponential gain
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

variable {x : Base N} (f : Probe x m)

lemma Probe.poly (d : NoSelf N) (p : 0 ≤ β) (j k : ℕ)
    {t : ℝ} (v : 0 ≤ t) :
    let Z (z : ℂ) := ∫ b, localize e β j k f.fn x z b ∂lawSample N
    0 ≤ Z 0 ∧ Real.exp (((m:ℝ)-2*k)*(n+1)*t) * (Z 0).re ≤ (Z t).re := by
  have r := test_form p j k f.type x (f.pinning (n+1))
  exact r.compare ((localize_sep e p j k f.type.cont x).entire _)
    (localize_angle e d p j k f.type.cont x) v

lemma Probe.gain (d : NoSelf N) (p : 0 ≤ β) (k : ℕ)
    {t : ℝ} (v : 0 ≤ t) :
    Real.exp (((m:ℝ)-2*k)*(n+1)*t) * (inserted e β k f.fn).re ≤
      (response e β k f.fn x t).re := by
  rw [← response_zero e β k f.fn x]
  have h := response_limit e d p k f.type.cont x
  exact le_of_tendsto_of_tendsto
    ((Complex.continuous_re.continuousAt.tendsto.comp (h 0)).const_mul _)
    (Complex.continuous_re.continuousAt.tendsto.comp (h t))
    (Eventually.of_forall fun j => (f.poly e d p j k v).2)


end Charge

#print axioms Charge.Probe.poly
#print axioms Charge.Probe.gain

end YMCS.Torus.WilsonLoop.Time
