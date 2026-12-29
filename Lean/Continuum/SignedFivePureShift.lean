import SignedFivePureReadout
import CloverShellLocal
/-! Domination by a translated test is used only under the positive pure law. -/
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
open Real
variable {i s d g a b u : ℕ} {C δ : ℝ}

variable {n w j : ℕ} {B D H E W t : ℝ} {P Q : Probe → ℕ → ℝ → Prop}
variable {M : Shape} {f : Probe} {σ : Perm} {e : Axis}

variable {ι : Type} {x : ι → Index} {u₀ : ι → Probe}

variable {q : Mesh 1} {c l : ℝ}

open Torus.Vacuum.Forest
variable {w₀ : ι → Index}

variable {η : ℝ} {S : Finset (Site N)}

theorem pure_shift (β : ℝ) (f g : Probe) (z : Site N)
    (u : ∀ U : Field N, f.f (input U) ≤ g.f (input (slide z U))) :
    readout β 0 N f ≤ readout β 0 N g := by
  rw [gauge_exact _ 0,gauge_exact _ 0]
  have v := (Laws.actual_positive N β 0).1
  apply div_le_div_of_nonneg_right _ v.le
  let K := fun U : Field N => Torus.gauge β U * g.f (input U)
  have h : Integrable K (prior N) := (query N g).weight (gauge_integrable β)
  have e : (∫ U, K (slide z U) ∂prior N) = ∫ U, K U ∂prior N := by
    rw [← integral_map (slide_law z).measurable.aemeasurable, (slide_law z).map_eq]
    rw [(slide_law z).map_eq]
    exact h.aestronglyMeasurable
  refine le_trans ?_ (le_of_eq e)
  refine integral_mono ((query N f).weight (gauge_integrable β))
    ((slide_law z).integrable_comp_of_integrable h) fun U => ?_
  change Torus.gauge β U * f.f (input U) ≤ Torus.gauge β (slide z U) * g.f (input (slide z U))
  rw [stationary_gauge N β z U]
  exact mul_le_mul_of_nonneg_left (u U) (Torus.gauge_pos _ _).le

lemma slide_twice (x y : Site N) (U : Field N) : slide x (slide y U) = slide (x+y) U := by
  funext z
  change U ((z.1+x)+y,z.2) = U (z.1+(x+y),z.2)
  rw [add_assoc]

end YMCS.Marked.Shell.LocalPhase
end
