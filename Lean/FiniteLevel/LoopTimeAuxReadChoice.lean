import LoopTimeAuxPositive
/-!
# Changing finite equality decision procedures at contracted spin endpoints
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

namespace Aux
open YMCS.TimeCycle
variable [DecidableEq I] [DecidableEq J] {n : ℕ}

open Plane YMCS.TimeCycle
open scoped Kronecker
variable {n : ℕ}

omit [DecidableEq I] in
lemma read_change {r a : DecidableEq I} {W M : T n → Mat I} {p : Bool} {s t : T n}
    {V H : Mat I} {z : ℂ} (q : @readOp I _ r n W M p s t V H = z) :
    @readOp I _ a n W M p s t V H = z := by
  rw [Subsingleton.elim a r]
  exact q
variable (B C W : T n → Mat I) (x y : X I) (s t : T n)

variable (even : Even (Fintype.card I)) (d : ∀ t, (W t).det=1)
    (unit : ∀ t, W t * (W t)ᴴ = 1) (h : ∀ t, (B t).PosSemidef)
include even d unit h

lemma read_choice (r : DecidableEq (Many I)) (p : Bool) (eq : upper x = p) :
    @readOp (Many I) _ r n (fun j => spinLink (W j)) (fun j => sheet (B j) (C j))
      p s t (srcOp (ket x)) (srcOp (ket y))ᴴ =
    spinSign p * (2*sign s t) * (GaugeTime.raw B C W).adjugate (y,t) (x,s) := by
  exact read_change (read_positive B C W x y s t even d unit h _ eq)

end Aux
end Charge

#print axioms Charge.Aux.read_change
#print axioms Charge.Aux.read_choice

end YMCS.Torus.WilsonLoop.Time
