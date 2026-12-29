import SignedFiveInterchange
/-! Evaluate the inner signed expectation before applying any norm. -/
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

variable {J : Field (Cells.fine l M) → ℂ}
def fixedRead (β : ℝ) (k : ℤ) (f : Comparison.Test M) (J : Field (Cells.fine l M) → ℂ)
    (W : Field M) :=
  Torus.expectation β k (fun U => J U * frozen l W f U)

theorem fixed_formula (β : ℝ) (k : ℤ) (p : 0 ≤ s) (f : Comparison.Test M)
    (b : Measurable J) (y : ∀ U, ‖J U‖ ≤ 1) :
    outgoing β k s f J =
      ∫ V, (weightAt l s V:ℂ) * fixedRead β k f J (noise l V) ∂prior M := by
  have a := through_int β k p f b y
  have r (U : Field (Cells.fine l M)) :
      density β k U * (J U * ((pulled l p f).w U:ℂ)) =
      ∫ V, through β k s f J U V ∂prior M := by
    rw [common_noise,← mul_assoc,mul_comm,← integral_mul_const]
    rfl
  rw [adjoint_price β k p f b y,Torus.expectation]
  simp_rw [r]
  rw [integral_integral_swap a,← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun V => ?_)
  simp only [fixedRead,Torus.expectation,← mul_div_assoc,← integral_const_mul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  simp only [through,gateWeight]
  ring

end YMCS.Marked.Shell.LocalPhase
end
