import SignedFiveNoise
import CloverShellCascadeReady
/-! Uniform noise bound on every aligned input approaching the fixed torus. -/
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

lemma volume_down {V : ℝ} (o : Mesh 1) (e : o.sides = Cells.fine l M)
    (b : Forest.count o.sides / (beta 1 o.a)^3 ≤ V) :
    Forest.count M ≤ V*cooling l o^3 := by
  have g := (div_le_iff₀ (pow_pos (beta_pos o) 3)).mp b
  rw [e,Forest.count_dilation,← cooling_eq l o,mul_pow] at g
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < (l.val:ℝ)^3)
  exact g.trans_eq (by ring)

theorem noise_rate (L : Period) (l : ℕ+) (p : 0 < τ) (j : ℕ) :
    ∀ᶠ o : Mesh 1 in approach thermalNode L, ∀ M : Shape, o.sides = Cells.fine l M →
      noiseCost M (cooling l o/τ) (portion l*MarkFlow.radius (cooling l o)) ≤ o.a^j := by
  have x : Tendsto (id : Mesh 1 → Mesh 1) (approach thermalNode L)
      (approach thermalNode L) := tendsto_id
  obtain ⟨V,g⟩ := exists_gt (MarkFlow.boxRatio L)
  filter_upwards [(MarkFlow.ratio_limit x).eventually (gt_mem_nhds g),
    (cool_limit (L:=L) l).eventually (portion_noise p (portion_pos l) V (↑(j+1:ℕ))),
    (cool_limit (L:=L) l).eventually (inverse_scale l j)] with o a b c M e
  refine ((b M (volume_down o e a.le)).trans c).trans_eq ?_
  have h := o.pos
  rw [cooling_eq,beta,mul_one]
  field_simp

end YMCS.Marked.Shell.LocalPhase
end
