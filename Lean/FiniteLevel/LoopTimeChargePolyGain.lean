import LoopTimeChargeUnblock
/-!
# Unconditional gain for the charged polynomial lattice action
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

variable (e : (N 2).val = n+1)

lemma localize_zero (d : NoSelf N) (β : ℝ) (j k : ℕ) (f : Line N → ℂ) (x : Base N)
    (b : Sample N) :
    localize e β j k f x 0 b = f (loop e b) * Plane.charge β j k b.1 := by
  rw [localize,interaction_zero e d,source,stream,frozen_det,Plane.charge,
    all_faces e,prod_mul_distrib,mul_assoc]
  rfl

lemma poly_gain (d : NoSelf N) (p : 0 ≤ β) (j k m : ℕ) {x y : Base N} (a : x ≠ y)
    {t : ℝ} (v : 0 ≤ t) :
    let Z (z : ℂ) := ∫ b, localize e β j k (chargedPair x y m) x z b ∂lawSample N
    0 ≤ Z 0 ∧ Real.exp (((m:ℝ)-2*k)*(n+1)*t) * (Z 0).re ≤ (Z t).re := by
  have l := pair_pos x y m
  have r := test_form p j k l x (pair_shift a m (n+1))
  exact r.compare ((localize_sep e p j k l.cont x).entire _)
    (localize_angle e d p j k l.cont x) v

end Charge

#print axioms Charge.localize_zero
#print axioms Charge.poly_gain

end YMCS.Torus.WilsonLoop.Time
