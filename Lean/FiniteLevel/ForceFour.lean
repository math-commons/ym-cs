import ForceApprox
/-!
# The four physical slots of one time link are distinct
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

variable (x : Base N)
def touched : Finset (Place N) :=
  {slot e (x,0),slot e (previous x 0,0),slot e (x,1),slot e (previous x 1,1)}

def four (f : Plane.Edge N → ℂ) :=
  (f (x,0) * f (previous x 0,0)) * (f (x,1) * f (previous x 1,1))

lemma distinct_slot (d : NoSelf N) (j : Fin 2) :
    slot e (x,j) ≠ slot e (previous x j,j) := by
  intro y
  have v : point e (x,0) = point e (previous x j,0) := congrArg Prod.fst y
  exact previous_ne x d j (Prod.mk.inj ((point e).injective v)).1

lemma cross_slot (x y : Base N) : slot e (x,0) ≠ slot e (y,1) := by
  intro v
  have u : (1:Axis) = 0 := congrArg Prod.snd v
  exact one_ne_zero u

lemma touched_prod (d : NoSelf N) (f : Place N → ℂ) :
    (∏ i ∈ touched e x, f i) = four x (fun i => f (slot e i)) := by
  simp [touched,four,prod_insert,distinct_slot e x d,cross_slot e,mul_assoc]

lemma touched_card (d : NoSelf N) : (touched e x).card = 4 := by
  simp [touched,distinct_slot e x d,cross_slot e]

lemma cancel (d : NoSelf N) (β : ℝ) (f : Plane.Edge N → ℂ) (U : Field N) :
    four x (fun i => f i * damp (β/2) (slot e i) U) * toll β (touched e x) U = four x f := by
  have a (i : Place N) : damp (β/2) i U * (Real.exp (β/2*mark true i U) : ℂ) = 1 := by
    rw [damp,← Complex.ofReal_mul,← Real.exp_add,neg_add_cancel,Real.exp_zero,Complex.ofReal_one]
  rw [toll,Complex.ofReal_prod,touched_prod e x d]
  have y (g h : Plane.Edge N → ℂ) : four x g * four x h = four x (fun i => g i * h i) := by
    unfold four
    ring
  rw [y]
  simp only [mul_assoc,a,mul_one]

#print axioms touched_prod
#print axioms touched_card
#print axioms cancel

end Pulse
end YMCS.Torus.WilsonLoop.Time
