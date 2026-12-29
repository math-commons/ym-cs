import LoopTimeChargeBundleBound
/-!
# Signed contraction after averaging the auxiliary frame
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

lemma bundle_cont (β t : ℝ) : Continuous (bundle e x β t) :=
  ((spoke_cont e x β t _).mul (spoke_cont e x β t _)).mul
    ((spoke_cont e x β t _).mul (spoke_cont e x β t _))

lemma bundle_integral (d : EvenBox N) (p : 0 ≤ β) (k : ℤ) {y : Base N}
    (h : y.2 = x.2) (m : ℕ) (t : ℝ) :
    ‖∫ b, density β k b.1 * (chargedPair x y m (loop e b) * bundle e x β t b)
      ∂lawSample N‖ ≤ ‖Z N β k‖ := by
  have z : Continuous (fun b : Sample N =>
      density β k b.1 * (chargedPair x y m (loop e b) * bundle e x β t b)) :=
    ((density_continuous β k).comp continuous_fst).mul
      (((pair_pos x y m).cont.comp (loop_cont e)).mul (bundle_cont e x β t))
  rw [integral_prod_symm _ (z.integrable_of_hasCompactSupport (.of_compactSpace _))]
  simpa using norm_integral_le_of_norm_le_const
    (μ:=upright N) (Eventually.of_forall (bundle_bound e x d p k h m t))

end Charge

#print axioms Charge.bundle_cont
#print axioms Charge.bundle_integral

end YMCS.Torus.WilsonLoop.Time
