import LoopTimeChargeEntire
/-!
# Exponential gain for a winding insertion with an analytic continuation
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

lemma Admits.compare {D : ℝ} {m n : ℕ} {f : ℝ → ℂ} {g : ℂ → ℂ}
    (a : Admits D m n f) (d : Differentiable ℂ g) (e : ∀ t, g (angle t) = f t)
    {u : ℝ} (p : 0 ≤ u) :
    0 ≤ g 0 ∧ Real.exp (((m:ℝ)-D)*(n+1)*u) * (g 0).re ≤ (g u).re := by
  obtain ⟨I,i,c,F,h⟩ := a
  rw [along_angles d (F.entire m n) (fun t => (e t).trans (h t).symm)]
  exact ⟨F.nonnegative m n,F.gain m n p⟩

end Charge

#print axioms Charge.Admits.compare

end YMCS.Torus.WilsonLoop.Time
