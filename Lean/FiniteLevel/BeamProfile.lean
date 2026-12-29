import BeamApprox
import TrackPhysical
/-!
# Positive transfer approximation for the true forward cofactor profile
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

namespace Beam
open Track
open Interlace
open Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
open Plane Charge.Aux YMCS.TimeCycle
variable {I J : Type} [Fintype I] [Fintype J]


open Plane
open Vacuum.Forest.Coupling
variable {n j k : ℕ} {β : ℝ}
variable (e : (N 2).val = n+1)
variable {ρ : Line N → Mat J} {M : Links N → Mat J}
    {B : Fin (n+1) → Links N → Mat J}
    {L R : Fin (n+1) → Mat J} {f : Fin (n+1) → Links N → ℂ}

variable [DecidableEq J] {V : Mat J} 
    (p : Bool) {F : Field N → ℂ}

variable (x : Base N)

def amplitude (β : ℝ) (k : ℕ) (t : Aux.T n) :=
  ∫ U, (Torus.gauge β U:ℂ) * (opened e x p p 0 t U * (dirac U).det ^ k) ∂prior N

def profile (β : ℝ) (k : ℕ) (t : Aux.T n) :=
  amplitude e p x β k t / Z N β ((k+1:ℕ):ℤ)

theorem modeled (a : 0 ≤ β) (k : ℕ) :
    Approximated p (amplitude e p x β k) := by
  have l (g) : Commute (openGate p x) (coupled x g) := (openGate_comm _ _ _).symm
  have r (g) : Commute (openGate p x)ᴴ (coupled x g) := (closeGate_comm p x g).symm
  have w : Realizes e (fun U => (dirac U).det^k) := by
    simpa only [circuits,List.map_nil,List.prod_nil,mul_one] using realizes_charged e k []
  have h := approximate e p a (coupled_rep e x) l r w
  have u (t) : opened e x p p 0 t =
      Track.full e (coupled x) (markedSteps (openGate p x) p t coupledWeight) :=
    open_eq e x p p 0 t
  unfold amplitude
  simp_rw [u]
  exact h

theorem cap (d : EvenBox N) (a : 1 ≤ β) (k : ℕ) (t : Aux.T n) :
    ‖profile e p x β k t‖ ≤ 12 := by
  have b := open_bound e x p p 0 t d a k (f:=fun _ _ => 1)
    (fun _ => continuous_const) (by simp)
  simpa only [lineMean,Watch.spatial,prod_const_one,one_mul] using! b

#print axioms modeled
#print axioms cap

end Beam
end YMCS.Torus.WilsonLoop.Time
