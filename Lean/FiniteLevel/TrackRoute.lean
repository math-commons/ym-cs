import TrackPhase
/-!
# Transported adjugate with arbitrary additional contractive spatial color observations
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

def route (D : Fin (n+1) → Links N → Mat Hub) (U : Field N) :=
  ∑ i, ∑ j, rawCofactor e x x p q s t U i j *
    readOp (fun r => dualWire x (line e U r)⁻¹)
      (fun r => D r (Plane.links e U r)) p s t (ignite i) (release j)

lemma route_id (U : Field N) :
    jointRead e x p q s t D U =
    spinSign p * (2*sign s t) * route e x p q s t D U := by
  simp only [jointRead,coupled,colours,inv_inv,openGate,closeGate_sum,route]
  exact factorized e x x p q s t U _ _ _ _

theorem routed (d : EvenBox N) (b : 1 ≤ β) (k : ℕ)
    (h : ∀ i, Continuous (D i)) (v : ∀ i X, small (D i X))
    (a : ∀ i, Continuous (f i)) (u : ∀ i X, ‖f i X‖ ≤ 1) :
    ‖lineMean e β k f (route e x p q s t D)‖ ≤ 12 := by
  rw [← phase e (phase_norm p s t) (route_id e x p q s t)]
  exact with_tests e x p q s t d b k h v a u

#print axioms route_id
#print axioms routed

end Track
end YMCS.Torus.WilsonLoop.Time
