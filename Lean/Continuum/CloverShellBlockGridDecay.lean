import CloverShellBlockGridUniform
/-! A scalar failure estimate faster than the relevant physical power removes the first failure for the signed insertion. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Vacuum Torus.Vacuum.Comparison Torus.Vacuum.Forest.Repeated
open Torus.Vacuum.Slice.Continuation.Combined.Axial RegularCover
namespace MarkFlow
variable {l : ℕ+} {τ F D γ ε K μ : ℝ} {p : Setup l τ k}
variable {J I : Laws M} {m : ℕ}
open Torus.Cells Torus.Vacuum.Slice.Continuation
variable {W : Laws N} {T : Field N → ℂ}
variable {A : Channel N M} {t : ℝ} {u v : Field N → ℝ}
open Unpaired
variable {q : Mesh 1} {L : Period}

variable {ι : Type*} {G : Filter ι} {Q : ι → Mesh 1}

def ratioCost (q : Mesh 1) (k : ℤ) (f : Comparison.Test q.sides) (c : ℂ)
    (T : Field q.sides → ℂ) :=
  firstCost q k f c T / ‖Z q.sides (beta 1 q.a) k‖

def scalarFailure (q : Mesh 1) (k : ℤ) (f : Comparison.Test q.sides) (d : ℕ) :=
  firstVariation q k f / (q.a^d * ‖Z q.sides (beta 1 q.a) k‖)

theorem negligible {d : ℕ} {B : ℝ} {f : ∀ i, Comparison.Test (Q i).sides}
    {T : ∀ i, Field (Q i).sides → ℂ} {c : ι → ℂ}
    (u : ∀ᶠ i in G, (Q i).a^d * firstCost (Q i) k (f i) (c i) (T i) ≤ B * firstVariation (Q i) k (f i))
    (v : Tendsto (fun i => scalarFailure (Q i) k (f i) d) G (𝓝 0)) :
    Tendsto (fun i => ratioCost (Q i) k (f i) (c i) (T i)) G (𝓝 0) := by
  have t := v.const_mul B
  rw [mul_zero] at t
  refine squeeze_zero' (Eventually.of_forall fun i => ?_) ?_ t
  · exact div_nonneg (integral_nonneg fun U => mul_nonneg (norm_nonneg _) ((f i).lo U))
      (norm_nonneg _)
  filter_upwards [u] with i a
  have e := pow_pos (Q i).pos d
  have j := norm_pos_iff.mpr (grid_nz k (Q i))
  rw [ratioCost,scalarFailure,← mul_div_assoc,div_le_div_iff₀ j (mul_pos e j),
    ← mul_assoc,mul_comm (firstCost _ _ _ _ _)]
  exact mul_le_mul_of_nonneg_right a j.le
end MarkFlow

end YMCS.Marked.Shell
end
