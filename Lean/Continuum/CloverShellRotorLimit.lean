import CloverShellRotorPower
/-! Along any cofinal collection of these stationary windows the conditional part of the rescaled two-point function tends to zero. -/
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

theorem local_vanish {I : Type*} {G : Filter I} {B : I → ℝ} {M : I → Shape}
    {D : ∀ i, Window l (M i)} {V : ∀ i, Field (M i)} {x y : ∀ i, Site (fine l (M i))}
    (a j : Torus.Label) (p : ℝ) (hr : 0 < r) (hd : 0 < δ) (hk : 0 < K)
    (b : Tendsto B G atTop)
    (h : ∀ᶠ i in G, Located (D i) τ (B i) ε k c K r)
    (f : ∀ᶠ i in G, flat (radius (B i)) (V i))
    (s : ∀ᶠ i in G, δ*B i ≤ dist (locate (y i)) (locate (x i))) :
    Tendsto (fun i => ((B i ^ p : ℝ):ℂ) *
      localCov (D i) τ (B i) k (V i) (x i) (y i) a j) G (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    ?_ ((pair_zero l K ε p hr hd).comp b)
  filter_upwards [b.eventually (eventually_gt_atTop 0),h,f,s] with i t u v e
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos t p)]
  exact pair_bound u hk v (x i) (y i) a j e p

end
end YMCS.Torus.Vacuum.Comparison
