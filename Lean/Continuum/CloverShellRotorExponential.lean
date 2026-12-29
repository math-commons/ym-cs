import CloverShellRotorNormalize
/-! Exponentiation is local in the weighted norm on displacement observables. -/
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

open YMCS.Ward.Path YMCS.Evaluation YMCS.MeanSeries
variable {v : Site (fine l M) → ℝ} {d₀ : ℝ}

open NormedSpace
open scoped Matrix.Norms.Operator
variable {u : Modes l M → Axis → ℝ}

lemma rotation_weight (p : 0 < b) (q : 2*b ≤ 1/2)
    (h : ∀ j, Weighted μ univ (atFree v) d₀ (fun x => ↑(u x j)) b)
    (i j : Color) :
    Weighted μ univ (atFree v) d₀
      (fun x => exp (Vacuum.algebra (u x)) i j - (1:Block) i j) (4*(2*b)) := by
  let G := MeanSeries.generator (id : Axis → Axis) b
  let D := exp G - 1
  have n : ‖D i j‖ ≤ 4*(2*b) := exp_near G (gen_bound id p.le) q i j
  have t := (weighted_price (divideAxis b u) (divide_unit p h) (divide_weight p h)
    (D i j)).mono n
  have m (x : Modes l M) : evaluate (unitPoint (divideAxis b u x) (divide_unit p h x)) (D i j) =
      exp (Vacuum.algebra (u x)) i j - (1:Block) i j := by
    let y := unitPoint (divideAxis b u x) (divide_unit p h x)
    rw [show D = exp G - 1 from rfl,Matrix.sub_apply,map_sub]
    change MeanSeries.read y (exp G) i j - MeanSeries.read y 1 i j = _
    rw [read_exp,read_one]
    unfold y G
    rw [gen_eval,show (fun a => b * divideAxis b u x (id a)) = u x by
      funext a; exact mul_div_cancel₀ _ p.ne']
  rw [← funext m]
  exact t

end
end YMCS.Torus.Vacuum.Comparison
