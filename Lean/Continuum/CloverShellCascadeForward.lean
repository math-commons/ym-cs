import CloverShellCascadePrice
/-! The common exponential gain survives arbitrary subsequent accepted kernels up to an explicit variation ratio. -/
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

variable (S : Finset I) (x : I → Site (fine l M)) (a : I → Torus.Label) (z : I → ℂ)

lemma shifts_meas (D : Window l M) (τ B : ℝ) (k : ℤ) :
    Measurable (fun V => ∏ i ∈ S, shifts x a z D τ B k V i) :=
  Finset.measurable_prod _ fun i _ => (mu_meas D τ B k (x i) (a i)).sub measurable_const

lemma remainder_meas (D : Window l M) (τ B : ℝ) (k : ℤ) :
    Measurable (remainderWord S x a z D τ B k) :=
  ((D.cut.meas_apply _ ((density_continuous _ _).mul
    (shifted_cont S x a z _)).measurable).div (mass_meas D τ B k)).sub (shifts_meas S x a z D τ B k)

def errorField (D : Window l M) (τ B : ℝ) (k : ℤ) :=
  kept D τ B k (remainderWord S x a z D τ B k)

theorem later_cost (h : Located D τ B ε k c K r) (g : 0 < K)
    (p : 0 ≤ B/τ) (e : 0 ≤ ε) (u : 1 ≤ B) (b : 0 ≤ H) (w : ∀ i ∈ S, ‖z i‖ ≤ H)
    {L : ℝ} (s : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → L ≤ dist (locate (x i)) (locate (x j)))
    {N : Shape} (A : Channel M N) (t : ℝ) :
    ‖capture A t (errorField S x a z D τ B k) / Z (fine l M) (l.val*B) k‖ ≤
      outRatio D τ B k * highFee l S.card K H ε r L B := by
  have q := fun V f => high_bound S x a z h g (V := V) f p e u b w s
  have m := remainder_meas S x a z D τ B k
  rw [norm_div]
  exact (div_le_div_of_nonneg_right (contract_capture A (kept_int p m q) t) (norm_nonneg _)).trans
    (kept_cost p m q)

end
end YMCS.Torus.Vacuum.Comparison
