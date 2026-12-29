import CloverShellCoarseWordAverage
import CloverShellCoarseMeanAverage
import CloverShellCoarseBoth
/-! Two fixed-torus criteria in terms of physical averages or aligned torus shapes and a single comparison cube. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Bridge.Chart
namespace Unpaired
variable {ι : Type*} {F : Filter ι} {o : ι → Mesh 1}
variable {r i : ℕ} {L : Period} {δ : ℝ}
variable {s m d b j : ℕ} {B C D t u v : ℝ} {f : Probe}
variable {P : Probe → ℕ → ℝ → Prop}

theorem fixed_averages (k : ℤ) {θ : ℝ} (a : 0 ≤ θ) (b : θ < 1) (hg : 0 < g) (hR : 0 < R) :
    FixedTorusLimit g k R ↔ AverageFirst θ k.natAbs ∧ AverageWords θ k.natAbs := by
  rw [reduced_abs k hg hR,average_first_iff _ a b,average_words_iff _ a b]

def blockDifference (θ : ℝ) (l : ℕ) (q : Mesh 1) : ℝ :=
  ((cutMean (beta 1 q.a) l q.sides (diag 0) (depth q.a)).re -
   (cutMean (beta 1 q.a) l (cube (roundSide θ q)) (diag 0) (depth q.a)).re)/q.a^3

lemma block_difference (θ : ℝ) (l : ℕ) (q : Mesh 1) :
    reducedFirst l q - reducedFirst l (roundCube θ q) = blockDifference θ l q := by
  simp only [reducedFirst,cutFirst,roundCube,← sub_div,sub_sub_sub_cancel_right]
  rfl

theorem fixed_aligned (k : ℤ) {θ : ℝ} (a : 0 ≤ θ) (b : θ < 1) (hg : 0 < g) (hR : 0 < R) :
    FixedTorusLimit g k R ↔
      (∀ L ∈ sizes, ∃ z : ℝ, Tendsto (blockDifference θ k.natAbs) (blockNode θ L) (𝓝 z)) ∧
      SparseWords θ k.natAbs := by
  rw [fixed_one_grid_cut k a b hg hR]
  simp only [block_difference]
end Unpaired

end YMCS.Marked.Shell
end
