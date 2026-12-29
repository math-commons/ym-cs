import SignedFiveMarginalFee
/-! The shared noise moment remains bounded as soon as its linear exponent is bounded. -/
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

open Real Torus.Vacuum.Slice
variable {K : ℝ}

def paidNoise (o : ℕ+) (K s ρ : ℝ) (V : Field M) :=
  weightAt o s V * premium K s ρ (noise o V)

lemma paid_int (o : ℕ+) (K s ρ : ℝ) (M : Shape) :
    Integrable (paidNoise (M:=M) o K s ρ) (prior M) := by
  have a : Continuous (noise (M:=M) o) := continuous_id.mul continuous_const
  exact int_real ((((cont_std s).comp a).div_const _).mul ((premium_cont _ _ _).comp a))

lemma paid_average (o : ℕ+) (K s ρ : ℝ) (M : Shape) :
    (∫ V : Field M, paidNoise o K s ρ V ∂prior M) =
      (1+increment K s ρ)^Fintype.card (Site M × Axis) := by
  letI := right_haar
  have h : MeasurePreserving (noise o) (prior M) (prior M) := by
    unfold noise prior
    exact measurePreserving_mul_right _ _
  have a := ((cont_std s).mul (premium_cont K s ρ)).measurable.aestronglyMeasurable
    (μ := Measure.map (noise o) (prior M))
  have z := integral_map h.measurable.aemeasurable a
  simp only [Pi.mul_apply] at z
  rw [h.map_eq,premium_integral,mul_pow] at z
  change (∫ V, std s (noise o V) / normal s ^ Fintype.card (Site M × Axis) *
      premium K s ρ (noise o V) ∂prior M) = _
  simp only [div_mul_eq_mul_div,integral_div,← z]
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ (Slice.normal_pos s).ne')

end YMCS.Marked.Shell.LocalPhase
end
