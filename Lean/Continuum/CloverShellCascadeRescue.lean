import CloverShellCascadeRule
/-! A subexponential allowance suffices for the remaining signed normalization. -/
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

def Stable :=
  ∀ P ∈ sizes, ∀ η : ℝ, 0 < η → ∀ᶠ q in approach thermalNode P,
    R.lossRatio q ≤ Real.exp (η * cooling l q)

lemma pure_stable (A : Rule l τ 0) : A.Stable := by
  intro P _ η b
  refine Eventually.of_forall fun q => ?_
  have e : 0 < cooling l q := div_pos (beta_pos _) (by positivity)
  apply le_trans _ (Real.one_le_exp (by positivity : 0 ≤ η * cooling l q))
  unfold lossRatio
  split
  · exact outRatio_pure _ (A.valid q)
  exact zero_le_one

lemma split_fee (l : ℕ+) (n : ℕ) (K H ε r δ : ℝ) (q : Mesh 1) :
    Real.exp ((r*δ/2)*cooling l q) * stepFee l n K H ε r δ q =
      stepFee l n K H ε r (δ/2) q := by
  unfold stepFee highFee
  rw [← mul_div_assoc,mul_left_comm,← Real.exp_add]
  ring_nf

theorem controlled (t : R.Stable) {P : Period} (f : P ∈ sizes)
    (n : ℕ) (v : 0 ≤ H) (d : 0 < δ) (p : ℝ) :
    Tendsto (fun q => cooling l q ^ p *
      (R.lossRatio q * stepFee l n R.K H R.ε R.r δ q)) (approach thermalNode P) (𝓝 0) := by
  have b := R.rate
  refine squeeze_zero' ?_ ?_ (mesh_fee l n R.K H R.ε p b (half_pos d))
  · refine Eventually.of_forall fun q => ?_
    have z : 0 < cooling l q := div_pos (beta_pos _) (by positivity)
    have a : 0 ≤ R.lossRatio q := by
      unfold lossRatio
      split
      · exact outRatio_nonneg _ _ _ _
      exact le_rfl
    exact mul_nonneg (by positivity) (mul_nonneg a (fee_nonneg _ _ _ _ _ _ _ v))
  filter_upwards [t P f (R.r*δ/2) (by positivity)] with q u
  have z : 0 < cooling l q := div_pos (beta_pos _) (by positivity)
  rw [← split_fee]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right u (fee_nonneg _ _ _ _ _ _ _ v)) (by positivity)

end Rule

end
end YMCS.Torus.Vacuum.Comparison
