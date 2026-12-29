import CloverShellTangentGenerator
/-! Apply the signed price to the full nonlinear SU(2) rotation around a stationary center. -/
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

open YMCS.Marked.Patch YMCS.MeanSeries YMCS.Evaluation
variable [LinearOrder (Free l M)] {μ : Measure (Modes l M)}
    {R b : ℝ} {e : Edge l M}

open NormedSpace
open scoped Matrix.Norms.Operator

def turn (t R : ℝ) (x : Modes l M) (e : Edge l M) : Block :=
  exp (Vacuum.algebra (fill (offset W (t*(2*R)) (Slice.wave (pointAt R x))) e))

lemma turn_price (h : 0 < R) (a : ∀ i, ‖highInput W (t*(2*R)) e i‖ ≤ b)
    (s : 2*b ≤ 1/2) (i j : Fin 2) :
    Price μ univ (fun x => turn W t R x e i j - (1:Block) i j) (4*(2*b)) := by
  let G := spin (highInput W (t*(2*R)) e)
  let D := exp G - 1
  have n : ‖D i j‖ ≤ 4*(2*b) := exp_near G (spin_bound a) s i j
  have p := (absolute_price (@pointAt M l R) (unit_at h) (point_price (μ := μ) h)
    (D i j)).mono n
  have f (x : Modes l M) : evaluate (unitPoint (pointAt R x) (unit_at h x)) (D i j) =
      turn W t R x e i j - (1:Block) i j := by
    let v := unitPoint (pointAt R x) (unit_at h x)
    rw [show D = exp G - 1 from rfl,Matrix.sub_apply,map_sub]
    change MeanSeries.read v (exp G) i j - MeanSeries.read v 1 i j = _
    rw [read_exp,read_one]
    unfold v G
    rw [spin_value]
    rfl
  rw [← funext f]
  exact p

end
end YMCS.Torus.Vacuum.Comparison
