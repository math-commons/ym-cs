import ShellTail
/-!
# From a compact bound on characteristic functions to a Schwartz test
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.Flow
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
open FiveBox FiveBox.CapSignal
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight
open Stencil
variable {N M : Shape} {β x y C δ : ℝ} {k : ℤ} {l n m r j : ℕ} {P : Period → ℝ}
open FiveBox.SiteCut FiveBox.LocalDet Torus.Vacuum.Forest
variable {D c : ℝ}
open Mirror.Perturb Halving
namespace Physical
variable {I : Type} {lmt : Filter I} {W U : I → Shape} {b g : I → ℝ} {L H : Period}
variable {t : ℝ} {z : ℂ} {d : ℕ}

namespace EnergyShell
open scoped FourierTransform SchwartzMap
variable {i : Axis} {a h : ℝ} {ψ : 𝓢(ℝ, ℂ)}
theorem estimate {f g : ℝ → ℂ} (ψ : 𝓢(ℝ, ℂ))
    (a : Integrable (fun t => f t * weight ψ t))
    (b : Integrable (fun t => g t * weight ψ t))
    (c : ∀ t, ‖f t‖ ≤ 1) (d : ∀ t, ‖g t‖ ≤ 1)
    (e : ∀ t, ‖freq t‖ ≤ n → ‖f t - g t‖ < 1 / ((n:ℝ)+1)) :
    ‖(∫ t, f t * weight ψ t) - ∫ t, g t * weight ψ t‖ ≤ ∫ t, errorWeight ψ n t := by
  rw [← integral_sub a b]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
    (ae_of_all _ fun _ => norm_nonneg _) (error_integrable ψ n) (ae_of_all _ fun t => ?_))
  dsimp only
  rw [← sub_mul,norm_mul,errorWeight]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [mask]
  split
  · exact (e t ‹_›).le
  exact (norm_sub_le _ _).trans (by linarith only [c t,d t])

lemma at_zero (ψ : 𝓢(ℝ, ℂ)) (z : ℂ) :
    (∫ t, z * weight ψ t) = z * ψ 0 := by
  rw [integral_const_mul]
  have y := invert ψ 0
  simp only [oscillate,Complex.ofReal_zero,mul_zero,Complex.exp_zero,one_mul] at y
  rw [← y]

lemma width (ψ : 𝓢(ℝ, ℂ)) (a : 0 < δ) :
    ∃ n, (∫ t, errorWeight ψ n t) < δ :=
  ((tail ψ).eventually (gt_mem_nhds a)).exists

#print axioms estimate
#print axioms at_zero
#print axioms width
end EnergyShell
end Physical
end YMCS.Marked.FiniteLevel.Flow
