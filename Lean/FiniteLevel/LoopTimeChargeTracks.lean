import LoopTimeChargeBundle
/-!
# Exact dependence on each line of time links and incident spatial edge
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

def Tracks (U V : Field N) (x : Base N) := ∀ t, line e U t x = line e V t x

def Crosses (U V : Field N) (i : Plane.Edge N) := ∀ t, Plane.links e U t i = Plane.links e V t i

variable {U V : Field N} {x : Base N}

lemma frame_eq (a : Line N) (h : Tracks e U V x) (t : Fin (n+1)) :
    frame e (U,a) t x = frame e (V,a) t x := by
  unfold frame stream
  induction t using Fin.induction with
  | zero => rfl
  | succ t ih => rw [follow_succ,follow_succ,Pi.mul_apply,Pi.mul_apply,ih,h]

lemma loop_eq (a : Line N) (h : Tracks e U V x) : loop e (U,a) x = loop e (V,a) x := by
  change frame e (U,a) (Fin.last n) x * line e U (Fin.last n) x * (a x)⁻¹ =
    frame e (V,a) (Fin.last n) x * line e V (Fin.last n) x * (a x)⁻¹
  rw [frame_eq e a h,h]

lemma pair_eq {y : Base N} (m : ℕ) (a : Line N) (h : Tracks e U V x) (q : Tracks e U V y) :
    chargedPair x y m (loop e (U,a)) = chargedPair x y m (loop e (V,a)) := by
  simp only [chargedPair,entry,loop_eq e a h,loop_eq e a q]

lemma spoke_eq (β t : ℝ) (a : Line N) {i : Plane.Edge N} (h : Tracks e U V x)
    (s : Tracks e U V (src i)) (w : Tracks e U V (dst i)) (u : Crosses e U V i) :
    spoke e x β t i (U,a) = spoke e x β t i (V,a) := by
  apply prod_congr rfl
  intro j _
  simp only [shiftFactor,spot,deformed,frame_eq e a h,source,stream,s _,w _,u _]

end Charge

#print axioms Charge.frame_eq
#print axioms Charge.loop_eq
#print axioms Charge.pair_eq
#print axioms Charge.spoke_eq

end YMCS.Torus.WilsonLoop.Time
