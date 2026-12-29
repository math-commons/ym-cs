import LoopTimeChargeBundleMean
/-!
# The physical signed upper bound costs four plaquettes per time step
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

lemma upper (d : EvenBox N) (p : 0 ≤ β) (k : ℕ) {y : Base N}
    (h : y.2 = x.2) (m : ℕ) (t : ℝ) :
    ‖response e β k (chargedPair x y m) x t‖ ≤
      Real.exp (4*(n+1)*fee β t) * ‖Z N β k‖ := by
  let C := 4*(n+1)*fee β t
  have a : response e β k (chargedPair x y m) x t * (Real.exp (-C) : ℂ) =
      ∫ b, density β k b.1 * (chargedPair x y m (loop e b) * bundle e x β t b)
        ∂lawSample N := by
    rw [response,← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun b => ?_)
    dsimp only [twisted,C]
    rw [bundle_eq e x (no_self d)]
    ring
  have r := bundle_integral e x d p (k:ℤ) h m t
  rw [← a,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_neg,
    ← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),mul_comm] at r
  exact r

end Charge

#print axioms Charge.upper

end YMCS.Torus.WilsonLoop.Time
