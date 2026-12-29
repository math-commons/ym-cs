import CloverShellCascadeWord
/-! At level zero the two routed limits are unconditionally equivalent to the original fixed-torus target. -/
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

def Words (θ : ℝ) :=
  ∀ n : ℕ, 2 ≤ n → ∀ a : Fin n → Torus.Label, ∀ X ∈ separated n, ∃ z : ℂ,
    Tendsto (R.word a) (strideNode (blockPower l.val θ) univ X) (𝓝 z)

theorem products_iff {j : ℕ} (A : Rule l τ j) (t : A.Stable) (m : 1 < l.val)
    (v : 0 < θ) (b : θ < 1) :
    SeparatedProducts j ↔ A.Words θ := by
  rw [stride_all j (w := blockPower l.val θ) (radix_scale m v.le b)]
  unfold OnStride Words
  exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun a =>
    forall_congr' fun _ => forall_congr' fun h => exists_congr fun z => A.word_limit t m v h a z

theorem routed_iff (A : Rule l τ k.natAbs) (t : A.Stable) (m : 1 < l.val)
    (v : 0 < θ) (b : θ < 1) {g R₀ : ℝ} (a : 0 < g) (z : 0 < R₀) :
    FixedTorusLimit g k R₀ ↔ A.Diagonal θ ∧ A.Words θ := by
  rw [reduced_abs k a z,A.diagonal_iff m v b,A.products_iff t m v b]

theorem zero_iff (A : Rule l τ 0) (m : 1 < l.val)
    (v : 0 < θ) (b : θ < 1) {g R₀ : ℝ} (a : 0 < g) (z : 0 < R₀) :
    FixedTorusLimit g 0 R₀ ↔ A.Diagonal θ ∧ A.Words θ :=
  routed_iff (k := 0) A A.pure_stable m v b a z

end Rule

end
end YMCS.Torus.Vacuum.Comparison
