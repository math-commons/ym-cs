import LoopStepNarrowLimit
/-!
# Comparing unscaled low variables on nested charts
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

namespace Step
open Reference Vacuum.Forest

namespace Canonical
open YMCS.Torus YMCS.Torus.Vacuum
open YMCS.Torus.Vacuum.Slice YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open Comparison Comparison.Window
open YMCS.HighForm
open Combined Combined.Axial Combined.Axial.RegularCover
open Forest.Repeated
open YMCS.AnalyticHistory YMCS.SeriesGradient Angular
open ScoreRows ScoreRows.Propagation ScoreRows.Propagation.Assembly
open ScoreRows.Propagation.Assembly.Moving

variable {l : ℕ+} {M : Shape} {β τ t c ε δ b η γ D : ℝ}
    {A A' P P' : Field (fine l M) → ℝ}
    {B : Branch l M β τ A} {B' : Branch l M β τ A'}
    {E : Branch l M β τ P} {E' : Branch l M β τ P'}
    {J J' : Laws (fine l M)} {W W' : Comparison.Window l M}
    {u : AngleSlot M → ℝ} {hs : 0 ≤ heat τ ε}

variable {t' c' δ' : ℝ}

structure Nested (t c t' c' : ℝ) : Prop where
  small : 0 < t
  large : 0 < t'
  open_box : 0 < c
  fits : c*t ≤ c'*t'

def scaleTo (t t' : ℝ) : (AngleSlot M → ℝ) →L[ℝ] (AngleSlot M → ℝ) :=
  (t/t') • ContinuousLinearMap.id ℝ _

namespace Nested
variable (d : Nested t c t' c')
include d

theorem exp (u : AngleSlot M → ℝ) :
    expPoint t' (scaleTo t t' u) = expPoint t u := by
  have z : t'/2*(t/t')=t/2 := by
    field_simp [d.large.ne']
  unfold expPoint atField
  congr 1
  change ((t'/2) • (assemble M ((t/t') • u))) = _
  rw [map_smul,smul_smul,z]

theorem norm (u : AngleSlot M → ℝ) :
    ‖scaleTo t t' u‖ = t/t' * ‖u‖ := by
  change ‖(t/t') • u‖ = _
  rw [norm_smul,Real.norm_of_nonneg (div_pos d.small d.large).le]

theorem inside (b : ‖u‖ ≤ c) : ‖scaleTo t t' u‖ ≤ c' := by
  rw [d.norm,div_mul_eq_mul_div,div_le_iff₀ d.large,mul_comm]
  exact (mul_le_mul_of_nonneg_right b d.small.le).trans d.fits

theorem domain {r s : ℝ} (x : c < r) (y : c' < s) :
    ∃ a : ℝ, c < a ∧ ∀ u : AngleSlot M → ℝ, ‖u‖ < a →
       ‖u‖ < r ∧ ‖scaleTo t t' u‖ < s := by
  have g : 0 < t/t' := div_pos d.small d.large
  have p : t/t' * c < s := by
    rw [div_mul_eq_mul_div,mul_comm t c]
    exact ((div_le_iff₀ d.large).mpr d.fits).trans_lt y
  refine ⟨min r (s/(t/t')),lt_min x ((lt_div_iff₀' g).mpr p),?_⟩
  intro u h
  rw [d.norm]
  exact ⟨(lt_min_iff.mp h).1,(lt_div_iff₀' g).mp (lt_min_iff.mp h).2⟩

end Nested
end Canonical

end Step

#print axioms Step.Canonical.Nested.exp
#print axioms Step.Canonical.Nested.norm
#print axioms Step.Canonical.Nested.inside
#print axioms Step.Canonical.Nested.domain

end YMCS.Torus.WilsonLoop.Time
