import WatchBound
/-!
# One finite time history in the SU(2) Wilson regulator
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

namespace Watch
open Pulse Interlace
open Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

open Plane
open Vacuum.Forest.Coupling
variable {n j k m : ℕ} {β : ℝ}
variable (e : (N 2).val = n+1)

variable {L : Type} (B : Choices (Plane.Links N) L)

def markedTest (β : ℝ) (j k n : ℕ) (x : Base N) (f : Fin (n+1) → L) (t : ℝ) :=
  ∫ X, ∫ a, ∫ v, watch (fun i => B.fn (f i)) X *
    (kernel (Bridge.rotate src dst) (bond β j) X (kick (pin x t)⁻¹ a v) *
      frozen β j k X v) ∂(iid (upright N) (n+1)) ∂(upright N) ∂(iid (sides N) (n+1))

theorem represented (p : 0 ≤ β) (j k n : ℕ) (x : Base N) :
    Forms L n (2*k) (markedTest B β j k n x) := by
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
  have result := forms (sides N) (upright N) r (rotate_continuous src dst)
    (Bridge.rotate_mul _ _) (bond_rotate _ _ β j) a u A.m A.positive
    (bond_continuous β j) (pin x) v y B n
  unfold markedTest
  simpa only [ρ,A,frozen_spin] using result

lemma flip (β : ℝ) (j k n : ℕ) (x : Base N) (f : Fin (n+1) → L) (t : ℝ) :
    markedTest B β j k n x f (-t) = markedTest B β j k n x f t := by
  unfold markedTest
  apply integral_congr_ae
  refine Eventually.of_forall fun X => ?_
  dsimp only
  conv_lhs => rw [← integral_mul_left_eq_self _ (Pulse.mirror N)]
  simp only [flip_kick]

#print axioms represented
#print axioms flip

end Watch
end YMCS.Torus.WilsonLoop.Time
