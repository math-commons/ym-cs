import ForceFour
/-!
# Local tests for one interaction factor at a complex argument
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

open Vacuum.Forest
variable (x : Base N) {c D : ℝ}
variable {R : ℝ} {w : ℂ}

def literal (β : ℝ) (w : ℂ) (i : Plane.Edge N) (s : Sample N) :=
  Complex.exp (pure β w (flux e x i s))
def adjusted (β : ℝ) (w : ℂ) (i : Plane.Edge N) (s : Sample N) :=
  Complex.exp (bentExp β w (mark true (slot e i) s.1) (flux e x i s))

lemma approx_entry (d : EvenBox N) (p : Prices 1 D) (b : 4 ≤ β)
    (y : Mirror.Funded N β k D c) (r : 1 ≤ R) (a : R^2 ≤ β) (h : ‖w‖ ≤ R)
    (i : Plane.Edge N) (g : Line N) :
    Approx β k c (touched e x)
      (fun U => adjusted e x β w i (U,g) * damp (β/2) (slot e i) U)
      (fun U => literal e x β w i (U,g) * damp (β/2) (slot e i) U)
      (amp R) (loss R β) := by
  have l (U : Field N) := envelope r a h (mark_nn true (slot e i) U)
    (tag_le e U i) (flux_square e (no_self d) x (U,g) i)
  have u : Continuous (fun U => flux e x i (U,g)) :=
    (flux_cont e x i).comp (continuous_id.prodMk continuous_const)
  have H : Continuous (fun U => literal e x β w i (U,g)) :=
    (continuous_const.mul (Complex.continuous_ofReal.comp u)).cexp
  have J : Continuous (fun U => adjusted e x β w i (U,g)) :=
    ((continuous_const.mul (Complex.continuous_ofReal.comp u)).sub
      (continuous_const.mul (Complex.continuous_ofReal.comp (mark_cont true (slot e i))))).cexp
  have q : 0 < amp R := Real.exp_pos _
  refine Approx.single d p b y _ (Budget.localize _ q J ?_ (fun U => (l U).2.1))
    (Budget.localize _ q H ?_ (fun U => (l U).1)) ?_
  · intro U V t
    simp only [adjusted,flux_support e x i g t,Facet.agree_mark t]
  · intro U V t
    simp only [literal,flux_support e x i g t]
  simp only [← sub_mul]
  refine Budget.localize _ (mul_pos (by unfold loss;positivity) q) (J.sub H) ?_ (fun U => (l U).2.2)
  intro U V t
  simp only [adjusted,literal,flux_support e x i g t,Facet.agree_mark t]

#print axioms approx_entry

end Pulse
end YMCS.Torus.WilsonLoop.Time
