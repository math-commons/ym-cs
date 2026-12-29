import CloverShellCascadeEnvelope
/-! Decay of the high fluctuation term after arbitrary fixed power rescaling. -/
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

theorem moment_vanish {J : Type*} {G : Filter J} {B : J → ℝ} {M : J → Shape}
    {D : ∀ i, Window l (M i)} {V : ∀ i, Field (M i)}
    {x : ∀ i, I → Site (fine l (M i))} (S : Finset I) (o : S.Nonempty)
    (a : J → I → Torus.Label) (p : ℝ) (hr : 0 < r) (hd : 0 < δ) (hk : 0 < K)
    (b : Tendsto B G atTop)
    (h : ∀ᶠ i in G, Located (D i) τ (B i) ε k c K r)
    (f : ∀ᶠ i in G, flat (radius (B i)) (V i))
    (s : ∀ᶠ i in G, ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
      δ*B i ≤ dist (locate (x i u)) (locate (x i v))) :
    Tendsto (fun i => ((B i ^ p : ℝ):ℂ) *
      momentAt (D i) τ (B i) k (V i) S (x i) (a i)) G (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    ?_ ((order_zero l K ε p S.card hr hd).comp b)
  filter_upwards [b.eventually (eventually_gt_atTop 0),h,f,s] with i t u v e
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos t p)]
  exact mul_le_mul_of_nonneg_left (moment_cluster u hk v S (x i) (a i) o e) (by positivity)

end
end YMCS.Torus.Vacuum.Comparison
