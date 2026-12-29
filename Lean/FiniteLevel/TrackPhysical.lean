import TrackPhase
import LoopTimeAuxPhysicalLine
/-!
# Endpoint estimate for the original Wilson adjugate with exact seam and orientation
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

namespace Track
open Pulse Interlace Watch
open Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]


open Plane
open Vacuum.Forest.Coupling
variable {n j k : ℕ} {β : ℝ}
variable (e : (N 2).val = n+1)
variable {ρ : Line N → Mat J} {M : Links N → Mat J}
    {B : Fin (n+1) → Links N → Mat J}
    {L R : Fin (n+1) → Mat J} {f : Fin (n+1) → Links N → ℂ}

open Charge.Aux
variable (x : Base N) (p q : Bool) (s t : Aux.T n)

open scoped Kronecker
variable {D : Fin (n+1) → Links N → Mat Hub}

theorem physical_bound (d : EvenBox N) (b : 1 ≤ β) (k : ℕ)
    (a : ∀ i, Continuous (f i)) (u : ∀ i X, ‖f i X‖ ≤ 1) :
    ‖lineMean e β k f (physicalTransport e x p q s t)‖ ≤ 12 := by
  rw [← phase e (O:=opened e x p q s t) (physicalFactor_norm p q s t)
    (physical_identity e x p q s t)]
  exact open_bound e x p q s t d b k a u

#print axioms physical_bound

end Track
end YMCS.Torus.WilsonLoop.Time
