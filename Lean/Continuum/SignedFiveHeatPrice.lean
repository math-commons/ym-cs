import SignedFiveHeatIntegral
import SignedFiveHeatSeries
/-! Each unscaled clover or energy mark saves a full inverse power of the coupling parameter. -/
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


open Torus.Bridge
variable {q : Mesh 1} {n d h j : ℕ} {b c t u v D B K : ℝ}
variable {s : Set ℝ} {f g : ℝ → ℂ}

variable {x : Fin n → Site N} {p : Fin n → Label} {S : Finset (Fin n)}

theorem Heated.price (a : Heated m F) (p₀ : Products β k N d B) (y : 0 < β) (h₀ : 0 < d)
    (b₀ : Charged n t G) (e : m+n ≤ d) :
    ‖Torus.expectation β k (fun U => F U * G U)‖ ≤
      (heatFee d / β)^m * jointPrice d B β t := by
  induction a generalizing n t G with
  | empty =>
    simp only [one_mul,pow_zero]
    exact b₀.price p₀ (by omega)
  | @insert m F H f₀ x h₁ ih =>
    rw [bin_integral y k f₀.word b₀ h₁ x]
    refine (norm_sum_le _ _).trans (le_trans (sum_le_sum ?_) (charged_sum y h₀ B t _ m))
    intro j _
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (fee_pos y j).le]
    exact mul_le_mul_of_nonneg_left (ih (bin_charge y b₀ h₁ x j) (by omega)) (fee_pos y j).le

theorem Heated.bound (a : Heated n F) (p₀ : Products β k N d B) (y : 0 < β) (h₀ : 0 < d)
    (e : n ≤ d) : ‖Torus.expectation β k F‖ ≤ (heatFee d / β)^n * baseBound d B := by
  simpa [jointPrice,baseBound] using a.price p₀ y h₀ (word_empty N).charged e

end YMCS.Marked.Shell.LocalPhase
end
