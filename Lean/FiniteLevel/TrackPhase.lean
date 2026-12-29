import TrackApply
import LoopTimeAuxTransport
/-!
# Removing the unit phase, without dividing by the determinant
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

lemma phase {O V : Field N → ℂ} {z : ℂ} (y : ‖z‖ = 1) (u : ∀ U, O U = z * V U)
    (β : ℝ) (k : ℕ) (f : Fin (n+1) → Links N → ℂ) :
    ‖lineMean e β k f O‖ = ‖lineMean e β k f V‖ := by
  have w (U) : (Torus.gauge β U:ℂ) * ((Watch.spatial e f U * O U) * (dirac U).det ^ k) =
      z * ((Torus.gauge β U:ℂ) * ((Watch.spatial e f U * V U) * (dirac U).det ^ k)) := by
    rw [u]
    ring
  unfold lineMean
  simp_rw [w]
  rw [integral_const_mul,mul_div_assoc,norm_mul,y,one_mul]

theorem transported (d : EvenBox N) (b : 1 ≤ β) (k : ℕ)
    (a : ∀ i, Continuous (f i)) (u : ∀ i X, ‖f i X‖ ≤ 1) :
    ‖lineMean e β k f (Aux.transport e x p q s t)‖ ≤ 12 := by
  rw [← phase e (O:=opened e x p q s t) (phase_norm p s t) (transport_identity e x p q s t)]
  exact open_bound e x p q s t d b k a u

#print axioms phase
#print axioms transported

end Track
end YMCS.Torus.WilsonLoop.Time
