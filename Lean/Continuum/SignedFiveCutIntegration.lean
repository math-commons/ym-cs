import SignedFiveCutRow
/-! Conditional expectation identity for the joint rejected weight, retaining the original Z. -/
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
variable {ι : Type}  {w s d y a b n j : ℕ}
variable {x : ι → Index} {u : ι → Probe} {q : Mesh 1}

variable {f : Probe} {t c l : ℝ} {i : ℕ}

variable {S : Finset (Site N)} {u₁ : Site N → Probe}

open MarkFlow
variable {δ : ℝ}

open Torus.Vacuum.Forest

variable {R E A B : Finset (Site N)}

variable {M : Shape} {o : ℕ+} {τ ρ : ℝ}
variable {X : Site M → Site N} {D H : Finset (Site M)} {B₀ : Site M → Probe}

variable {Y : Site M → Comparison.Test M} {W : Field M} {z : Site M}
open Torus.Vacuum.Colour

open Torus.Vacuum.Slice
variable {B : ℝ}

variable {J : Field (Cells.fine o M) → ℂ}

def appliedPay (β : ℝ) (k : ℤ) (D : Cut o M) (s : ℝ) (J : Field (Cells.fine o M) → ℂ)
    (U : Field (Cells.fine o M)) (V : Field M) :=
  jointWeight D s U V * (density β k U * J U)

lemma applied_integrable (β : ℝ) (k : ℤ) (D : Cut o M) {s : ℝ} (p : 0 ≤ s)
    (b : Measurable J) (y : ∀ U, ‖J U‖ ≤ 1) :
    Integrable (Function.uncurry (appliedPay β k D s J))
      ((prior (Cells.fine o M)).prod (prior M)) :=
  ((integ β k b y).comp_fst (prior M)).bdd_smul _
    (joint_weight_meas D s).aestronglyMeasurable
    (Eventually.of_forall fun a => gate_bdd o p (cutRow D a.1) a.1 a.2)

def cutLoss (β : ℝ) (k : ℤ) (D : Cut o M) {s : ℝ} (p : 0 ≤ s) (J : Field (Cells.fine o M) → ℂ) :=
  Torus.expectation β k (fun U => J U * ((D.fail p).w U:ℂ))

theorem cut_formula (β : ℝ) (k : ℤ) (D : Cut o M) {s : ℝ} (p : 0 ≤ s)
    (b : Measurable J) (y : ∀ U, ‖J U‖ ≤ 1) :
    cutLoss β k D p J =
      ∫ V, (weightAt o s V:ℂ) * heldRead β k D.reject J (noise o V) ∂prior M := by
  have a := applied_integrable β k D.reject p b y
  have r (U : Field (Cells.fine o M)) :
      density β k U * (J U * ((D.fail p).w U:ℂ)) =
      ∫ V, appliedPay β k D.reject s J U V ∂prior M := by
    rw [Cut.fail,row_noise,← mul_assoc,mul_comm,← integral_mul_const]
    rfl
  rw [cutLoss,Torus.expectation]
  simp_rw [r]
  rw [integral_integral_swap a,← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun V => ?_)
  simp only [heldRead,Torus.expectation,← mul_div_assoc,← integral_const_mul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  simp only [appliedPay,jointWeight]
  ring

end YMCS.Marked.Shell.LocalPhase
end
