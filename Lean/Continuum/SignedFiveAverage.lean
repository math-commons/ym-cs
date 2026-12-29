import SignedFiveConditional
/-! Pay for large common noise once after signed cancellation in the inner integral. -/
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

open Torus.Vacuum.Forest Torus.Vacuum.Slice
open Torus.Vacuum.Colour YMCS.LatticePaths
open YMCS.TreeQuotient (segment rev)
open scoped Matrix.Norms.L2Operator
variable {M : Shape} {l : ℕ+} {v ρ : ℝ} {R : ℕ}
variable {s t : ℝ} {f : Comparison.Test M} {x : Site M}
variable {τ : ℝ}
variable {n : ℕ} {B u : ℝ} {y : Fin m → Site M} {P : Fin m → Comparison.Test M}
variable {A : Fin n → Field (Cells.fine l M) → ℂ} {z : Fin n → Site (Cells.fine l M)}

variable {J : Field (Cells.fine l M) → ℂ} {C : ℝ}

lemma spikes_nn (s ρ : ℝ) (U : Field (Cells.fine l M)) (V : Field M) :
    0 ≤ spikes s ρ U V :=
  sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (Cut.kernel_nn s U V)
    (Real.exp_pos _).le) (Real.exp_pos _).le

theorem common_bound (p : 0 ≤ s) (b : Measurable J) (y : ∀ U, ‖J U‖ ≤ 1)
    (a : 0 ≤ u) (c : 0 ≤ C)
    (h : ∀ W, ‖fixedRead β k f J W‖ ≤ C)
    (g : ∀ W, quiet W ρ → ‖fixedRead β k f J W‖ ≤ u) :
    ‖outgoing β k s f J‖ ≤ u + noiseCost M s ρ * C := by
  let X := (1 : Field (Cells.fine l M))
  have i := (weight_int l s M).mul_const u
  have j := (spikes_int s ρ X).mul_const C
  have r : (∫ V, weightAt l s V * u + spikes s ρ X V * C ∂prior M) =
      u + noiseCost M s ρ * C := by
    rw [integral_add i j,integral_mul_const,integral_mul_const,spikes_avg,weight_mass,one_mul]
  rw [fixed_formula β k p f b y,← r]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) (i.add j)
      (.of_forall fun V => ?_))
  change ‖(weightAt l s V:ℂ) * fixedRead β k f J (noise l V)‖ ≤
    weightAt l s V * u + spikes s ρ X V * C
  have w := weight_nn l s V
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg w]
  by_cases e : quiet (noise l V) ρ
  · exact (mul_le_mul_of_nonneg_left (g _ e) w).trans
      (le_add_of_nonneg_right (mul_nonneg (spikes_nn _ _ _ _) c))
  unfold quiet at e
  push Not at e
  obtain ⟨d,e⟩ := e
  exact (mul_le_mul (spikes_pay p X V d e) (h _) (norm_nonneg _) (spikes_nn _ _ _ _)).trans
    (le_add_of_nonneg_left (mul_nonneg w a))

end YMCS.Marked.Shell.LocalPhase
end
