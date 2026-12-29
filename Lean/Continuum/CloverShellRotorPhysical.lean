import CloverShellRotorDistance
/-! Exponential clustering for the true first conditional covariance between any two clover labels, in all directions. -/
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

def localCov (D : Window l M) (τ B : ℝ) (k : ℤ) (V : Field M)
    (x y : Site (fine l M)) (a j : Torus.Label) :=
  windowMean D τ B k V (fun U => Torus.Y (l.val*B) U x a * Torus.Y (l.val*B) U y j) -
    muAt D τ B k V x a * muAt D τ B k V y j

theorem local_cluster (h : Located D τ B ε k c K r) (z : 0 < K)
    (f : flat (radius B) V) (x y : Site (fine l M)) (a j : Torus.Label) :
    ‖localCov D τ B k V x y a j‖ ≤
      2*(factor l K 1*(B^ε)^2)^2 * Real.exp (r*6) * toward r x y := by
  letI : LinearOrder (Free l M) := LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  obtain ⟨g,U,Z,m,h₀⟩ := h V f
  have p := h₀.rate
  have t := marked_weight Z h₀ z (away_lip p x) (y := x) le_rfl a
  have u := marked_weight Z h₀ z (toward_lip p x) (y := y) le_rfl j
  have v := Separates.cov (h₀.mixing (at_growth (away_lip p x))
    (v := atFree (toward r x)) (fun i => dual_exact _ _ _))
    t (by unfold away; positivity) u (by unfold toward; positivity)
  rw [localCov,m.mean,m.mean,m.2 (fun U => Torus.Y (l.val*B) U x a * Torus.Y (l.val*B) U y j)
    ⟨(Y_continuous _ _ _).mul (Y_continuous _ _ _),
    fun g W => by simp only [Y_rotated]⟩]
  apply v.trans
  rw [show away r x x = 1 by simp [away],show r*6 = r*3+r*3 by ring,Real.exp_add]
  exact le_of_eq (by ring)

end
end YMCS.Torus.Vacuum.Comparison
