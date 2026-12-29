import SignedFiveReference
/-! Absolute integrability is used only to interchange the two finite-volume integrations. -/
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

def gateWeight (l : ℕ+) (s : ℝ) (f : Comparison.Test M)
    (U : Field (Cells.fine l M)) (V : Field M) :=
  (weightAt l s V:ℂ) * frozen l (noise l V) f U

lemma gate_meas (l : ℕ+) (s : ℝ) (f : Comparison.Test M) :
    Measurable (Function.uncurry (gateWeight l s f)) := by
  have a : Measurable (weightAt (M:=M) l s) :=
    ((cont_std s).measurable.comp (noise_meas l M)).div_const _
  exact (Complex.continuous_ofReal.measurable.comp (a.comp measurable_snd)).mul
    (Complex.continuous_ofReal.measurable.comp (f.meas.comp
      (((noise_meas l M).comp measurable_snd).mul ((meas_predict l M).comp measurable_fst))))

lemma gate_bdd (l : ℕ+) (p : 0 ≤ s) (f : Comparison.Test M)
    (U : Field (Cells.fine l M)) (V : Field M) :
    ‖gateWeight l s f U V‖ ≤ 1 / normal s ^ Fintype.card (Site M × Axis) := by
  rw [gateWeight,norm_mul,Complex.norm_real,frozen,Complex.norm_real,
    Real.norm_of_nonneg (f.lo _)]
  exact (mul_le_of_le_one_right (norm_nonneg _) (f.hi _)).trans (kernel_bound p _ _)

def through (β : ℝ) (k : ℤ) (s : ℝ) (f : Comparison.Test M)
    (J : Field (Cells.fine l M) → ℂ) (U : Field (Cells.fine l M)) (V : Field M) :=
  gateWeight l s f U V * (density β k U * J U)

lemma through_int (β : ℝ) (k : ℤ) (p : 0 ≤ s) (f : Comparison.Test M)
    (b : Measurable J) (y : ∀ U, ‖J U‖ ≤ 1) :
    Integrable (Function.uncurry (through β k s f J)) ((prior (Cells.fine l M)).prod (prior M)) :=
  ((integ β k b y).comp_fst (prior M)).bdd_smul _
    (gate_meas l s f).aestronglyMeasurable
    (Eventually.of_forall fun a => gate_bdd l p f a.1 a.2)

end YMCS.Marked.Shell.LocalPhase
end
