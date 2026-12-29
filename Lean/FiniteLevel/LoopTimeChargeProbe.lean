import LoopTimeChargeScreen
/-!
# A prescribed charge with arbitrary positive-type spectators on one line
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

structure Probe (x : Base N) (m : ℕ) where
  fn : Line N → ℂ
  type : PositiveType fn
  bound : ∀ g, ‖fn g‖ ≤ 1
  depends : ∀ g h : Line N, (∀ y : Base N, y.2 = x.2 → g y = h y) → fn g = fn h
  pinning : ∀ (l : ℕ) (t : ℝ) (g : Line N), Complex.exp ((m:ℂ) * l * angle t) * fn g =
    fn ((pin x t)^l*g)

variable {x : Base N} (e : (N 2).val = n+1) (f : Probe x m)

def Probe.central (β t : ℝ) (a : Line N) (U : Field N) :=
  f.fn (loop e (U,a)) *
    (spoke e x β t (x,0) (U,a) * spoke e x β t (previous x 0,0) (U,a))

lemma Probe.centre_cont (β t : ℝ) (a : Line N) :
    Continuous (f.central e β t a) :=
  (((f.type.cont.comp (loop_cont e)).mul
    ((spoke_cont e x β t (x,0)).mul (spoke_cont e x β t (previous x 0,0)))).comp
      (continuous_id.prodMk continuous_const))

lemma Probe.centre_bound (d : NoSelf N) (p : 0 ≤ β) (t : ℝ)
    (a : Line N) (U : Field N) : ‖f.central e β t a U‖ ≤ 1 := by
  rw [Probe.central,norm_mul,norm_mul]
  exact mul_le_one₀ (f.bound _) (by positivity)
    (mul_le_one₀ (spoke_bound e x d p _ _ _) (norm_nonneg _) (spoke_bound e x d p _ _ _))

end Charge

#print axioms Charge.Probe.centre_cont
#print axioms Charge.Probe.centre_bound

end YMCS.Torus.WilsonLoop.Time
