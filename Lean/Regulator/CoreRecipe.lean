import RayChoice
import CoreLimits
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.ObservationGrid
noncomputable section
open Refinements
variable {l : ℕ+} {R g b s : ℝ} {k : ℤ} {L : Period}

open Vacuum.Slice.Continuation.Combined.Axial
open RegularCover
variable {τ γ D D' V d : ℝ} {H : ℝ → ℝ} {p : Setup l τ k}

def Recipe.coefficients (r : Recipe l τ k) :=
  CoefficientLimits r.setup r.γ r.D r.D' r.V r.d r.prices

theorem Recipe.of_coefficients (r : Recipe l τ k) (hl : 2 ≤ l.val)
    (e : r.coefficients) : r.test := r.charges.coefficients hl e

end
end YMCS.Torus.ObservationGrid
