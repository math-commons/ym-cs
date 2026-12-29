import LoopTimeChargeTest
/-!
# Positivity at an arbitrary positive-type winding seam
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

open Plane
open Vacuum.Forest.Coupling
variable {n j k m : ℕ} {β : ℝ}

lemma pin_zero {S : Type} [DecidableEq S] (x : S) : pin x 0 = 1 := by
  ext a
  by_cases e : a = x <;> simp [pin,pulse,angle,e,energy_zero]

lemma test_pos (p : 0 ≤ β) (j k n : ℕ) {f : Line N → ℂ}
    (l : PositiveType f) : 0 ≤ tested β j k n f 1 := by
  let x : Base N := 0
  obtain ⟨J,t,d,F,z,h,_,b⟩ := copies (modes (placed x)) (occupancy x) k
  obtain ⟨I,i,φ,u,a⟩ := bond_expansion (E:=Edge N) p j
  let ρ (g : Line N) := F (turn (colour g⁻¹))
  have r : Rotation (Line N) J ρ := h.rotation rotation_fock
  have y (s : ℝ) : ρ (pin x s)⁻¹ = energy z (angle s) := by
    unfold ρ
    rw [inv_inv,pin_colour,turn_energy]
    refine Eq.trans ?_ (b (angle s))
    apply congrArg F
    congr 1
    exact Subsingleton.elim _ _
  let A := model p j h
  haveI := right_invariant (upright N)

  have z' : ∀ t, ρ (1:Line N)⁻¹ = energy (fun _ : J => 0) (angle t) := by
    intro s
    simpa [pin_zero,angle,energy] using y 0
  have u' : ∀ _ : J, -(0:ℝ) ≤ 0 := by simp
  have result := admit (sides N) (upright N) r (rotate_continuous src dst)
    (Bridge.rotate_mul _ _) (bond_rotate _ _ β j) a u A.m A.positive
    l (bond_continuous β j) (fun _ => 1) (n:=n) (m':=0) (by simp) u' z'
  obtain ⟨D,d,c,H,E⟩ := result
  have eq := E 0
  simp only [angle,Complex.ofReal_zero,zero_mul,ρ,A,frozen_spin] at eq
  have result := H.nonnegative 0 n
  rw [eq] at result
  exact result

end Charge

#print axioms Charge.pin_zero
#print axioms Charge.test_pos

end YMCS.Torus.WilsonLoop.Time
