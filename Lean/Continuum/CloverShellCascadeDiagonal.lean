import CloverShellCascadeRule
/-! Recover the exact reference-subtracted limit on the full mesh filter from the routed real diagonal. -/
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

lemma diagonal_eq (m : 1 < l.val) (v : 0 < θ) {P : Period} (f : P ∈ sizes) :
    (fun q => (firstReal k q : ℂ)) =ᶠ[aligned l θ P] R.first := by
  have d : ∀ᶠ q in aligned l θ P, Divisible l θ q :=
    tendsto_principal.mp (tendsto_id.mono_left (show aligned l θ P ≤
      Filter.principal {q | Divisible l θ q} from inf_le_right))
  have w : aligned l θ P ≤ approach (thermalNode (R := 1)) P := inf_le_left
  filter_upwards [d,(first_available f R.run).filter_mono w,
    ((depth_grows m v P).eventually (eventually_ge_atTop 1)).filter_mono w] with q u y b
  have h : R.live q := y fun i => dvd_trans
    (dvd_pow_self _ (show gridDepth l.val θ q ≠ 0 by omega)) (u i)
  rw [first,dif_pos h]
  exact (R.step h).first (R.valid q)

def Diagonal (θ : ℝ) :=
  ∀ P ∈ sizes, ∃ z : ℝ, Tendsto R.first (aligned l θ P) (𝓝 (z:ℂ))

theorem diagonal_iff {j : ℕ} (A : Rule l τ j) (m : 1 < l.val) (v : 0 < θ) (b : θ < 1) :
    FirstEstimate j ↔ A.Diagonal θ := by
  rw [recover_first m v.le b]
  unfold AlignedFirst Diagonal
  exact forall_congr' fun _ => forall_congr' fun f => exists_congr fun _ =>
    tendsto_congr' (A.diagonal_eq m v f)

end Rule

end
end YMCS.Torus.Vacuum.Comparison
