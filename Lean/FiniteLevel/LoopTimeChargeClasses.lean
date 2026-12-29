import LoopTimeChargeSites
/-!
# Exact class-function identities for separated and coincident windings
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

def correlation (β : ℝ) (k m : ℕ) (x y : Base N) :=
  expectation β k (fun U => observable e x m U * conj (observable e y m U))

lemma distinct (β : ℝ) (k m : ℕ) {x y : Base N} (a : x ≠ y) :
    measured e β k (chargedPair x y m) = correlation e β k m x y := by
  rw [measured_eq e β k (pair_pos _ _ _).cont,correlation]
  apply congrArg
  funext U
  let f (z : Base N) (g : SU) := monomial m (conjugate g (winding e z U))
  have c (z : Base N) : Continuous (f z) :=
    (monomial_cont m).comp (f:=fun g => conjugate g (winding e z U))
      (by unfold conjugate;fun_prop)
  have y' := sites_integral a (c x) (g:=fun g => conj (f y g))
    (Complex.continuous_conj.comp (c y))
  rw [integral_conj] at y'
  simp only [chargedPair,entry,loop_conjugated]
  exact y'

lemma same (β : ℝ) (k m : ℕ) (x : Base N) :
    (∫ h, measured e β k (localPair x m h) ∂haar) = correlation e β k m x x := by
  have c : Continuous (fun g : Line N => ∫ h, localPair x m h g ∂haar) :=
    Bridge.cont _ (F:=fun g h => localPair x m h g) ((localPair_cont x m).comp continuous_swap)
  rw [measured_average e β k (f:=localPair x m) (localPair_cont x m),measured_eq e β k c,correlation]
  apply congrArg
  funext U
  simp only [localPair,pair_mean_id,loop_conjugated,char_invariant,integral_mul_const]
  rw [site_integral x (f:=fun g => monomial m (conjugate g (winding e x U)))
    ((monomial_cont m).comp (by unfold conjugate;fun_prop))]
  rfl

end Charge

#print axioms Charge.distinct
#print axioms Charge.same

end YMCS.Torus.WilsonLoop.Time
