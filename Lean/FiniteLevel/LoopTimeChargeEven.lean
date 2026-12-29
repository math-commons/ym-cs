import LoopTimeChargeExactGain
/-!
# Even boxes have no collapsed temporal face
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

lemma nontrivial_period (d : EvenBox N) (i : Axis) : (1 : ZMod (N i).val) ≠ 0 := by
  obtain ⟨r,q⟩ := d i
  unfold endIndex at q
  intro h
  have u := congrArg ZMod.val h
  rw [ZMod.val_one_eq_one_mod,ZMod.val_zero,Nat.mod_eq_of_lt (by omega)] at u
  omega

lemma no_self (d : EvenBox N) : NoSelf N := by
  rintro ⟨⟨x,y⟩,i⟩
  fin_cases i
  · simp [src,dst,δ,nontrivial_period d 0]
  · simp [src,dst,δ,nontrivial_period d 1]

end Charge

#print axioms Charge.nontrivial_period
#print axioms Charge.no_self

end YMCS.Torus.WilsonLoop.Time
