import GibbsObservation
import GibbsControl
set_option autoImplicit false
open MeasureTheory Metric Real Filter Finset
open scoped Topology Classical
noncomputable section
namespace YMCS.Gibbs
open Vertices Conditioning Function
variable {I J E α : Type} [NormedAddCommGroup E] [MeasurableSpace E]
    (V : Input I α E ℂ) (P : Parameters) (v : α → ℂ)
    {N b R : ℝ} {A : Cover I J N}

variable [Fintype I] [LinearOrder I]

variable [InnerProductSpace ℝ E] {V P v}

theorem Local.tighter (t : Local V P v A b) (hb : 0 ≤ b) (c : Coordinates V)
    (r : 1 ≤ R) (q : R ≤ P.δ/P.t) : Tight R (exponent V P v) := by
  have f {x : I → E} (hx : x ∈ box I R) := t.hasSum (grow hx q)
  have m (i j) : HasSum (link V P v i j) (matrix V P v i j) := (t.summable i j).hasSum
  intro x hx i z hz w hw
  have d := (f (inside hx i hz)).add (f (inside hx i hw))
  have g := (f (inside hx i (mid_mem hz hw))).mul_left 2
  refine (le_abs_self _).trans ((real_bound (d.sub g) ((m i i).mul_right (dist z w^2))
    (fun a => c.bend P v a r q hx i hz hw)).trans ?_)
  exact (mul_le_mul_of_nonneg_right ((t.diag hb i).trans
    (by norm_num : (1:ℝ)/1024 ≤ 1/16)) (sq_nonneg _)).trans_eq (by ring)

end YMCS.Gibbs
end
