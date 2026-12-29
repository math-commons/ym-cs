import WatchDerivatives
/-!
# Mixed moments with every normalized spatial history at every order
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
variable (f : Fin (n+1) → L)
open Vacuum.Forest
variable (x : Base N) {c D R : ℝ} {w : ℂ}
open YMCS.Marked.FiniteLevel.Flow.Physical

variable [Fintype L] [Nonempty L]

theorem moments (d : EvenBox N) (p : Prices 1 D) (b : 4 ≤ β)
    (y : Mirror.Funded N β k D c) (r : 1 ≤ R) (a : R^2 ≤ β)
    (q : 4*(k:ℝ)^2*R^2 ≤ β) (m : ℕ) :
    ‖mixedMoment e B f x β k m - mass e B f β k * Bell.wickMoment 4 m‖ ≤
      m.factorial * (diskCost k c R/β) / R^m := by
  have u := entire e B f x β k
  have v := Bell.gaussian_entire 4
  have z : Differentiable ℂ (fun w => mass e B f β k * Bell.gaussian 4 w) :=
    by fun_prop
  have t := Mirror.Perturb.cauchy (show 0 < R by linarith) m
    (fun z' _ => (u.sub z) z') (fun z' h => disk e B f x d p b y r a q h)
  rw [iteratedDeriv_sub u.contDiff.contDiffAt z.contDiff.contDiffAt,derivatives,
    iteratedDeriv_const_mul (f:=Bell.gaussian 4) _ v.contDiff.contDiffAt,
    Bell.gaussian_moment] at t
  exact t

#print axioms moments

end Watch
end YMCS.Torus.WilsonLoop.Time
