import TwinMixture
/-!
# Averaging cannot increase a uniform bound on the squared signal
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Paired
open YMCS.Torus
open YMCS.Level.PureGuard.Probe.Replica
variable {N : Shape} {k : ℤ} {β : ℝ} {n : ℕ}

open Vacuum Cells
variable {M L : Shape} {l : ℕ+} {T : Field M → Field N}

namespace Signal
open Comparison Slice Axes
open YMCS.Level.PureGuard
open YMCS.Torus.WilsonLoop.Time.Step

variable {I : Laws M} {n : ℕ} {V W : Field N} {J : Laws (Cells.fine l M)}

lemma contract {A B : Type} [MeasurableSpace A] [Fintype B]
    {μ : Measure A} [IsProbabilityMeasure μ] {C : ℝ}
    (f : B → A → ℂ) (i : ∀ b, Integrable (f b) μ)
    (u : ∀ z, ∑ b, ‖f b z‖^2 ≤ C) :
    ∑ b, ‖∫ z, f b z ∂μ‖^2 ≤ C := by
  let r := fun b => ‖∫ z, f b z ∂μ‖
  let g := fun b z => (2*r b)*‖f b z‖
  have j (b) : Integrable (g b) μ := (i b).norm.const_mul _
  have a (b) : 2*(r b)^2 ≤ ∫ z, g b z ∂μ := by
    have h := norm_integral_le_integral_norm (μ:=μ) (f b)
    simp only [g, integral_const_mul, sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left h (mul_nonneg (by norm_num) (norm_nonneg _))
  have d (z) : ∑ b, g b z ≤ ∑ b, (r b)^2 + C := by
    refine le_trans ?_ (add_le_add le_rfl (u z))
    rw [← Finset.sum_add_distrib]
    apply sum_le_sum
    intro b _
    change 2*r b*‖f b z‖ ≤ _
    nlinarith [sq_nonneg (r b - ‖f b z‖)]
  have t := integral_mono (integrable_finsetSum _ (fun b _ => j b))
    (integrable_const _) (fun z => d z)
  rw [integral_const,probReal_univ,one_smul,integral_finsetSum _ (fun b _ => j b)] at t
  have w := (sum_le_sum (s:=univ) (fun b _ => a b)).trans t
  rw [← Finset.mul_sum] at w
  change ∑ b, (r b)^2 ≤ C
  linarith

#print axioms contract

end Signal

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Paired
