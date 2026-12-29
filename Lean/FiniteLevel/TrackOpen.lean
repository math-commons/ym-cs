import TrackShift
import WeaveGate
/-!
# Uniform bound for the color-contracted open Wilson line with its fermionic endpoints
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

def opened (U : Field N) :=
  readOp (fun i => coupled x (line e U i)⁻¹)
    (fun i => coupledWeight (Plane.links e U i)) p s t (openGate p x) (closeGate q x)

lemma open_eq :
    opened e x p q s t = bareSpin e (coupled x) coupledWeight
      (before p s (openGate p x)) (after p s t (openGate p x) (closeGate q x)) := by
  funext U
  rw [opened,read_rotate]
  rfl

theorem open_bound (d : EvenBox N) (b : 1 ≤ β) (k : ℕ)
    (h : ∀ i, Continuous (f i)) (v : ∀ i X, ‖f i X‖ ≤ 1) :
    ‖lineMean e β k f (opened e x p q s t)‖ ≤ 12 := by
  have a (g) : Commute (openGate p x) (coupled x g) := (openGate_comm _ _ _).symm
  have z (g) : Commute (closeGate q x) (coupled x g) := (closeGate_comm _ _ _).symm
  rw [open_eq]
  exact (one_line e x (fun i g => start_comm p s i (a g))
    (fun i g => stop_comm p s t i (a g) (z g)) h v d b k).trans
    ((mul_le_mul_of_nonneg_right (two_gates x p q s t) (by norm_num : (0:ℝ) ≤ 6)).trans
      (by norm_num))

#print axioms open_eq
#print axioms open_bound

end Track
end YMCS.Torus.WilsonLoop.Time
