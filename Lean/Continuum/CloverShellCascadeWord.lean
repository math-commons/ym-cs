import CloverShellCascadeRescue
import CloverShellCascadeDiagonal
/-! The normalized error goes to zero at every moving separated configuration with arbitrary additional powers. -/
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Comparison
open Prediction Cells Slice Schur.Estimate LatticePaths
noncomputable section
variable {M : Shape} {l : ℕ+}
open Angular
variable {τ t r : ℝ} {A : Field (fine l M) → ℝ}
    {V : Field M} {U : Field (fine l M)}
    (W : Form (Slice.bare l M τ A V U))
    {D : Window l M} {F G : Field (fine l M) → ℂ}
    {β ε : ℝ}

open YMCS.Marked.Patch YMCS.Vertices YMCS.OutputRow YMCS.PatchLaw
open Slice.Continuation
variable {m H B : ℝ} {k : ℤ} {s : Scale l m H} {P : Parameters}
    {D₀ : RootIndex l M → HighSeries l M} {C : ℝ}
    {Z₀ : Form (Slice.bare l M τ Torus.energy V U)}

open scoped Matrix.Norms.L2Operator
variable {ρ d : ℝ} {hρ : 0 ≤ ρ} {a : Layer t}
    {B₀ E₀ : Branch l M β τ A} {J : Schur.Cov (fine l M)}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
open YMCS.Marked.Shell.MarkFlow
variable {α : ℝ}

variable {I : Type*} {D₁ c : ℝ}


open Forest (Tall flat pay_log)
variable {δ : ℝ} {n : ℕ}

open YMCS.Ward.Path
variable {K : ℝ} {v : Site (fine l M) → ℝ} {y : Site (fine l M)} {b : ℝ}

open YMCS.Marked YMCS.Marked.Stencil YMCS.Marked.Shell
variable {N : Shape}

open YMCS.Marked.Replicas YMCS.Marked.Shell.Unpaired
open Slice.Continuation.Combined.Axial.RegularCover
variable {q : Mesh 1} {X : Samples n} {L θ : ℝ}

namespace Rule
variable (R : Rule l τ k)

theorem word_negligible (t : R.Stable) (m : 1 < l.val) (v : 0 < θ)
    (h : X ∈ separated n) (a : Fin n → Torus.Label) (p : ℝ) :
    Tendsto (fun o => cooling l o.grid ^ p * ‖localRead k a o - R.word a o‖)
      (strideNode (blockPower l.val θ) univ X) (𝓝 0) := by
  obtain ⟨H,δ,b,d,e⟩ := prepare l k h
  have w := stride_le (blockPower l.val θ) univ X
  have g := (grid_tends X).mono_left w
  refine squeeze_zero' ?_ ?_ ((R.controlled t (P := X.1) h.1 n b.le d p).comp g)
  · refine Eventually.of_forall fun o => ?_
    have y : 0 < cooling l o.grid := div_pos (beta_pos _) (by positivity)
    positivity
  filter_upwards [on_lattice m v h R.run, e.filter_mono w,
    g.eventually ((cool_limit l).eventually (eventually_ge_atTop 1))] with o u j f
  have y : 0 < cooling l o.grid := div_pos (beta_pos _) (by positivity)
  have i : R.live o.grid := u
  simp only [Function.comp_apply,word,lossRatio,dif_pos i]
  exact mul_le_mul_of_nonneg_left ((R.step i).estimate (o := o) a (R.valid o.grid) R.pos
    R.loss.le f b.le j) (by positivity)

lemma word_limit (t : R.Stable) (m : 1 < l.val) (v : 0 < θ)
    (h : X ∈ separated n) (a : Fin n → Torus.Label) (z : ℂ) :
    Tendsto (localRead k a) (strideNode (blockPower l.val θ) univ X) (𝓝 z) ↔
    Tendsto (R.word a) (strideNode (blockPower l.val θ) univ X) (𝓝 z) := by
  apply agree_limit
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [Real.rpow_zero,one_mul] using R.word_negligible t m v h a 0

end Rule

end
end YMCS.Torus.Vacuum.Comparison
