import LoopTimeChargeSubtract
/-!
# Commuting independent Haar averages with physical expectation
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

lemma measured_eq (β : ℝ) (k : ℕ) {f : Line N → ℂ} (h : Continuous f) :
    measured e β k f =
      expectation β k (fun U => ∫ a, f (loop e (U,a)) ∂upright N) := by
  have y : Continuous (fun b : Sample N => f (loop e b) * density β k b.1) :=
    (h.comp (loop_cont e)).mul ((density_continuous β k).comp continuous_fst)
  rw [measured,inserted,expectation,integral_prod _ (y.integrable_of_hasCompactSupport
    (.of_compactSpace _))]
  simp only [integral_const_mul,mul_comm _ (density β k _)]

lemma measured_average (β : ℝ) (k : ℕ) {f : SU → Line N → ℂ}
    (h : Continuous f.uncurry) :
    (∫ y, measured e β k (f y) ∂haar) =
      measured e β k (fun g => ∫ y, f y g ∂haar) := by
  have u : Continuous (fun z : SU × Sample N =>
      f z.1 (loop e z.2) * density β k z.2.1) :=
    (h.comp (continuous_fst.prodMk ((loop_cont e).comp continuous_snd))).mul
      ((density_continuous β k).comp (continuous_fst.comp continuous_snd))
  simp only [measured,inserted,integral_div]
  rw [integral_integral_swap (u.integrable_of_hasCompactSupport (.of_compactSpace _))]
  simp only [integral_mul_const]

lemma measured_cont (β : ℝ) (k : ℕ) {f : SU → Line N → ℂ}
    (h : Continuous f.uncurry) :
    Continuous (fun y => measured e β k (f y)) := by
  have u : Continuous (fun z : SU × Sample N =>
      f z.1 (loop e z.2) * density β k z.2.1) :=
    (h.comp (continuous_fst.prodMk ((loop_cont e).comp continuous_snd))).mul
      ((density_continuous β k).comp (continuous_fst.comp continuous_snd))
  exact (Bridge.cont (lawSample N) (F:=fun y b =>
    f y (loop e b) * density β k b.1) u).div_const _

end Charge

#print axioms Charge.measured_eq
#print axioms Charge.measured_average
#print axioms Charge.measured_cont

end YMCS.Torus.WilsonLoop.Time
