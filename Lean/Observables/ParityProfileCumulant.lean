import ParityProfileContract
/-!
# Uniform elementwise bounds on the clipped Gaussian susceptibilities
-/
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate
namespace YMCS.Torus.ParityClover.Flow
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Curvature.Jet YMCS.Curvature.Jet.Sparse
open YMCS.Ward.Path YMCS.HighForm.Series
open PairStep.Inherited Bare
open Filter
open scoped Topology
variable {s : PairStep 1} {a : PairStep.Inherited s} (v : Resolution a)
    (T : CoreForm s.E s.p.t 0) {S : Finset (Free s.l s.M)} (X : Modes s.l s.M)


open YMCS.Curvature.Jet.Response

namespace Contraction
variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {U f g : Ω → ℝ} {C : ℝ}

lemma cost (h : ∀ X, ‖f X‖ ≤ C) : |∫ X, f X ∂μ| ≤ C := by
  simpa using norm_integral_le_of_norm_le_const (μ:=μ) (f:=f) (C:=C) (Eventually.of_forall h)

lemma cross (e : ∀ X, ‖U X‖ ≤ C) (a : ∀ X, ‖f X‖ ≤ 1) :
    |cov μ U f| ≤ 2*C := by
  rw [cov,two_mul]
  refine (abs_sub _ _).trans (add_le_add (cost μ ?_) ?_)
  · intro X
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (a X)).trans (e X)
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (cost μ a)).trans (cost μ e)

lemma triple (e : ∀ X, ‖U X‖ ≤ C) (a : ∀ X, ‖f X‖ ≤ 1) (d : ∀ X, ‖g X‖ ≤ 1) :
    |third μ U f g| ≤ 6*C := by
  have p := cross μ e (f:=fun X => f X * g X) (fun X => by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (d X)).trans (a X))
  have q := (mul_le_of_le_one_left (abs_nonneg _) (cost μ a)).trans (cross μ e d)
  have r := (mul_le_of_le_one_right (abs_nonneg _) (cost μ d)).trans (cross μ e a)
  rw [third]
  refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
  rw [abs_mul,abs_mul]
  linarith only [p,q,r]

#print axioms triple
end Contraction
end YMCS.Torus.ParityClover.Flow
end
