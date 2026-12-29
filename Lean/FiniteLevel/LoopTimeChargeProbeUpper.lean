import LoopTimeChargeProbeWall
/-!
# The four-column cost is unchanged by the entire spectator row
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

variable {x : Base N} (f : Probe x m)

lemma Probe.averaged (d : EvenBox N) (p : 0 ≤ β) (k : ℤ) (t : ℝ) :
    ‖∫ b, density β k b.1 * (f.fn (loop e b) * bundle e x β t b)
      ∂lawSample N‖ ≤ ‖Z N β k‖ := by
  have z : Continuous (fun b : Sample N =>
      density β k b.1 * (f.fn (loop e b) * bundle e x β t b)) :=
    ((density_continuous β k).comp continuous_fst).mul
      (((f.type.cont).comp (loop_cont e)).mul (bundle_cont e x β t))
  rw [integral_prod_symm _ (z.integrable_of_hasCompactSupport (.of_compactSpace _))]
  simpa using norm_integral_le_of_norm_le_const
    (μ:=upright N) (Eventually.of_forall (f.bounded e d p k t))

lemma Probe.upper (d : EvenBox N) (p : 0 ≤ β) (k : ℕ) (t : ℝ) :
    ‖response e β k (f.fn) x t‖ ≤
      Real.exp (4*(n+1)*fee β t) * ‖Z N β k‖ := by
  let C := 4*(n+1)*fee β t
  have a : response e β k (f.fn) x t * (Real.exp (-C) : ℂ) =
      ∫ b, density β k b.1 * (f.fn (loop e b) * bundle e x β t b)
        ∂lawSample N := by
    rw [response,← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun b => ?_)
    dsimp only [twisted,C]
    rw [bundle_eq e x (no_self d)]
    ring
  have r := f.averaged e d p (k:ℤ) t
  rw [← a,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_neg,
    ← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),mul_comm] at r
  exact r


end Charge

#print axioms Charge.Probe.averaged
#print axioms Charge.Probe.upper

end YMCS.Torus.WilsonLoop.Time
