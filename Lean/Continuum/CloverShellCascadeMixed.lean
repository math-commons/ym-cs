import CloverShellCascadeSubtract
/-! Separate the first insertion from the product of all remaining centered marks. -/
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

theorem mixed_cluster (h : Located D τ B ε k c K r) (z : 0 < K)
    (f : flat (radius B) V) (x : Site (fine l M)) (a : Torus.Label)
    (S : Finset I) (y : I → Site (fine l M)) (j : I → Torus.Label)
    {L : ℝ} (s : ∀ i ∈ S, L ≤ dist (locate (y i)) (locate x)) :
    ‖windowMean D τ B k V (fun U =>
      (Torus.Y (l.val*B) U x a - muAt D τ B k V x a) *
      ∏ i ∈ S, (Torus.Y (l.val*B) U (y i) (j i) - muAt D τ B k V (y i) (j i)))‖ ≤
      (2*(factor l K 1*(B^ε)^2))^(S.card+1) * Real.exp (r*6) * Real.exp (-(r*L)) := by
  letI : LinearOrder (Free l M) := LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  obtain ⟨g,U,Z,m,h₀⟩ := h V f
  have p := h₀.rate
  have t := marked_weight Z h₀ z (away_lip p x) (y := x) le_rfl a
  have u := remote_weight Z h₀ z S y j s
  have v := Separates.cov (h₀.mixing (at_growth (away_lip p x))
    (v := atFree (toward r x)) (fun i => dual_exact _ _ _))
    t (by unfold away; positivity) u (by positivity)
  simp only [m.mean]
  rw [m.2 (fun U => (Torus.Y (l.val*B) U x a - localMean Z k B ε x a) *
      ∏ i ∈ S, (Torus.Y (l.val*B) U (y i) (j i) - localMean Z k B ε (y i) (j i))) ⟨((Y_continuous _ _ _).sub continuous_const).mul
    (continuous_finsetProd _ (fun _ _ => (Y_continuous _ _ _).sub continuous_const)),
    fun g Y => by simp only [Y_rotated]⟩]
  rw [LocPrice.subtract h₀.center.law.1.int t u] at v
  apply v.trans
  rw [show away r x x = 1 by simp [away],show r*6 = r*3+r*3 by ring,Real.exp_add,pow_succ]
  exact le_of_eq (by ring)

end
end YMCS.Torus.Vacuum.Comparison
