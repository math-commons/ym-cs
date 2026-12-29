import LoopTimeChargeFar
/-!
# A signed two-plane contraction for each fixed auxiliary frame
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

variable (x : Base N)

variable {y : Base N}

lemma bundle_bound (d : EvenBox N) (p : 0 ≤ β) (k : ℤ) (h : y.2 = x.2)
    (m : ℕ) (t : ℝ) (a : Line N) :
    ‖∫ U, density β k U * (chargedPair x y m (loop e (U,a)) * bundle e x β t (U,a))
      ∂prior N‖ ≤ ‖Z N β k‖ := by
  obtain ⟨r,q⟩ := d 1
  have w := no_self d
  have v := two_planes (central x q) d β k (i:=0) (by change (0:Axis) ≠ 1;decide)
    (vertical e x w p t a x rfl) (vertical e x w p t a (previous x 1) rfl)
    (centralProbe_cont e x y m β t a) (near e x q w p t a) (far e x q w p t a)
    (centralProbe_wall e x q h m β t a) (centralProbe_bound e x w p y m t a)
  simpa only [centralProbe,vertical,bundle,mul_assoc] using v

end Charge

#print axioms Charge.bundle_bound

end YMCS.Torus.WilsonLoop.Time
