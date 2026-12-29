import PulseMixture
import PulseSpectrum
import LoopTimeChargeExactGain
/-!
# The temporal-link rotation at a single site in the polynomial model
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

namespace Pulse
open Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

open Plane
open Vacuum.Forest.Coupling
variable {n j k m : ℕ} {β : ℝ}
variable (e : (N 2).val = n+1)

def test (β : ℝ) (j k n : ℕ) (x : Base N) (t : ℝ) :=
  ∫ X, ∫ a, ∫ v, kernel (Bridge.rotate src dst) (bond β j) X (kick (pin x t)⁻¹ a v) *
    frozen β j k X v ∂(iid (upright N) (n+1)) ∂(upright N) ∂(iid (sides N) (n+1))

theorem test_form (p : 0 ≤ β) (j k n : ℕ) (x : Base N) :
    Band (2*k) (test β j k n x) := by
  obtain ⟨J,t,d,F,z,h,v,b⟩ := tensor (modes (placed x)) (spectrum x) k
  obtain ⟨I,i,φ,u,a⟩ := bond_expansion (E:=Edge N) p j
  let ρ (g : Line N) := F (turn (colour g⁻¹))
  have r : Rotation (Line N) J ρ := h.rotation rotation_fock
  have y (s : ℝ) : ρ (pin x s)⁻¹ = Charge.energy z (angle s) := by
    unfold ρ
    rw [inv_inv,pin_colour,turn_energy]
    refine Eq.trans ?_ (b (angle s))
    apply congrArg F
    congr 1
    exact Subsingleton.elim _ _
  let A := model p j h
  haveI := right_invariant (upright N)
  have result := mixture (sides N) (upright N) r (rotate_continuous src dst)
    (Bridge.rotate_mul _ _) (bond_rotate _ _ β j) a u A.m A.positive
    (bond_continuous β j) (pin x) v y n
  unfold test
  simpa only [ρ,A,frozen_spin] using result

#print axioms test_form

end Pulse
end YMCS.Torus.WilsonLoop.Time
