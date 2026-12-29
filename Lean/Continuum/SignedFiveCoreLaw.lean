import SignedFiveOuterWord
import SignedFiveWords
/-! Recompute the signed normalization with every face restricted. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


variable {n j : ℕ} {v u B C l c t : ℝ} {q : Mesh 1}
variable {x : Fin n → Site N} {A : Fin n → Field N → ℂ}
variable {J : (Field N → ℂ) → ℂ}

def coreLaw (β : ℝ) (k : ℤ) (t : ℝ) (F : Field N → ℂ) :=
  (∫ U in Laws.flatSet N t, density β k U * F U ∂prior N) /
    (∫ U in Laws.flatSet N t, density β k U ∂prior N)

lemma core_div (β : ℝ) (k : ℤ) (t : ℝ) (F : Field N → ℂ) (b : ℂ) :
    coreLaw β k t (fun U => F U / b) = coreLaw β k t F / b := by
  simp only [coreLaw,← mul_div_assoc,integral_div]
  ring

lemma core_ratio (q : Mesh 1) (k : ℤ) (t : ℝ) (F : Field q.sides → ℂ) :
    coreLaw (beta 1 q.a) k t F = innerMoment (beta 1 q.a) k t F /
      (coreZ q k t / Z q.sides (beta 1 q.a) k) := by
  rw [innerMoment,div_div_div_cancel_right₀ (grid_nz k q)]
  rfl

lemma core_difference {F : Field q.sides → ℂ} (b : ‖Torus.expectation (beta 1 q.a) k F‖ ≤ C)
    (h : Integrable (fun U => density (beta 1 q.a) k U * F U) (prior q.sides))
    (y : ‖outerMoment (beta 1 q.a) k t F‖ ≤ u)
    (g : ‖1 - coreZ q k t / Z q.sides (beta 1 q.a) k‖ ≤ u) (d : u ≤ 1/2) :
    ‖coreLaw (beta 1 q.a) k t F - Torus.expectation (beta 1 q.a) k F‖ ≤ 2*(C*u+u) := by
  have a := one_quotient (Torus.expectation (beta 1 q.a) k F)
    (outerMoment (beta 1 q.a) k t F) _ (g.trans d)
  rw [← moment_split h,sub_sub_cancel,sub_sub_cancel,moment_split h] at a
  rw [core_ratio]
  exact a.trans (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul b g (norm_nonneg _) ((norm_nonneg _).trans b)) y) (by norm_num))

end YMCS.Marked.Shell.LocalPhase
end
