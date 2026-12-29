import LoopTimeAuxCCArc
/-!
# The reflected scalar profile and local reversed hop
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

variable (e : (N 2).val = n+1)

variable (x y : Base N) (p q : Bool) (s t : T n)

open Track Interlace
variable {β : ℝ} {f : T n → Links N → ℂ}

open Beam

lemma cc_local (U : Field N) :
    localPair e x true true s U = localPair e x false false s U := by
  have h := arc_reverse U (Plane.point e (x,s)) (Plane.point e (x,s)) 0 1
  rw [inv_one,show flip 0 = 1 by simp [flip]] at h
  exact h

lemma cc_one (U : Field N) :
    nextPair e x false s U = prevPair e x true s U := by
  have h := arc_reverse U (Plane.point e (x,s)) (Plane.point e (x,finRotate _ s)) 1
    (line e U s x)
  rw [show flip 1 = 0 by simp [flip]] at h
  exact h

theorem same_scalar (β : ℝ) (k : ℕ) :
    reverseProfile e false x β k (Fin.last n) = Beam.profile e true x β k 0 := by
  have q : returned e x false false 0 (Fin.last n) = Track.opened e x true true 0 0 := by
    funext U
    rw [lower_last,upper_first,cc_local]
  simp only [reverseProfile,reverseAmplitude,q,Beam.profile,Beam.amplitude]

end Aux
end Charge

#print axioms Charge.Aux.cc_local
#print axioms Charge.Aux.cc_one
#print axioms Charge.Aux.same_scalar

end YMCS.Torus.WilsonLoop.Time
