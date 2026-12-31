import JetScalarVariation
/-!
# Exact recovery of the imaginary quadratic projection by a scalar probe
-/
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Jet.Sparse
open Vertices CountableRows Torus Torus.Vacuum
variable {ι α : Type} (V : Input ι α Colour.Triple ℂ) (P : Parameters)
    (v : α → ℂ) (X : ι → Colour.Triple)

open Filter
open scoped Topology
variable [LinearOrder ι] {S : Finset ι} (h : pulse S X)
    (hv : ∀ a, ‖v a‖ ≤ 1) (row : Row V P) (u : linearCoords V)

def reads (f : ℝ → ℝ) := ∀ r : ℝ, |r| ≤ 1 → f r =
    ((bulk V P v (r • X)).im + (bulk V P v ((-r) • X)).im)/2

include h hv row u

theorem read_error (f : ℝ → ℝ) (z : reads V P v X f) (r : ℝ) (b : |r| ≤ 1) :
    |f r - r^2*(quadratic V P v X).im| ≤ r^4*remainder P S 1 := by
  rw [z r b]
  exact scalar_bound (r:=r) (even_error V P v X h hv row u b)

theorem read_exact (f : ℝ → ℝ) (z : reads V P v X f) :
    Tendsto (fun r : ℝ => f r / r^2) (𝓝[≠] 0) (𝓝 (quadratic V P v X).im) :=
  limit (read_error V P v X h hv row u f z)

#print axioms read_exact
end YMCS.Curvature.Jet.Sparse
end
