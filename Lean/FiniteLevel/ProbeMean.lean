import WallProbe
/-!
# The norm of a complex wall probe is controlled by a nonnegative real insertion
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Matrix Finset
open scoped Topology Classical ComplexConjugate MatrixOrder ComplexOrder
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Torus.Bridge Torus.Bridge.Strip WilsonSlice

namespace Wall
variable {X G J : Type} [Fintype J] [TopologicalSpace X] [TopologicalSpace G]

open Plane Vacuum Vacuum.Comparison
variable {N : Shape} {d : ℕ} (e : (N 2).val = twice d + 1) (l : ℕ) (β r : ℝ)

theorem fixed_real (x : Links N) :
    fixed e l β r x = ((fixed e l β r x).re : ℂ) ∧ 0 ≤ (fixed e l β r x).re := by
  obtain ⟨I,t,v,b,H,a,_⟩ := unpaired (filled (Row N)) l
  rw [pinned_diagonal a,Complex.ofReal_re]
  exact ⟨rfl,Kernel.diag_nn _ _⟩

theorem probe_real {f : Links N → ℝ} (cf : Continuous f) :
    probe e l β r (fun x => (f x : ℂ)) =
      ↑(∫ x, f x * (fixed e l β r x).re ∂sides N) := by
  rw [disintegrate e l β r (f:=fun x => (f x : ℂ)) (Complex.continuous_ofReal.comp cf),← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [Complex.ofReal_mul,← (fixed_real e l β r x).1]

theorem probe_norm {f : Links N → ℂ} (cf : Continuous f) :
    ‖probe e l β r f‖ ≤ ∫ x, ‖f x‖ * (fixed e l β r x).re ∂sides N := by
  rw [disintegrate e l β r cf]
  apply (norm_integral_le_integral_norm _).trans_eq
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  obtain ⟨p,q⟩ := fixed_real e l β r x
  rw [norm_mul,congrArg norm p,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg q]

theorem probe_pos {f : Links N → ℝ} (cf : Continuous f) (p : ∀ x, 0 ≤ f x) :
    0 ≤ (probe e l β r (fun x => (f x : ℂ))).re := by
  rw [probe_real e l β r cf,Complex.ofReal_re]
  exact integral_nonneg fun x => mul_nonneg (p x) (fixed_real e l β r x).2

#print axioms fixed_real
#print axioms probe_real
#print axioms probe_norm
#print axioms probe_pos

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
