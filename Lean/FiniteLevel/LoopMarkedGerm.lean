import LoopMarkedFilter
import RootSplit

/-!
# Equality of series from an exponential identity in the real low-field germ
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.WilsonLoop.Marked
open YMCS.Vertices YMCS.CountableRows YMCS.Torus.Vacuum
open YMCS.Marked.Rows

open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.SpatialCost
open YMCS.Occurrence YMCS.Evaluation
variable {J K I : Type}

open Slice.ScoreRows.Propagation

def rc (u : J → ℝ) : J → ℂ := fun j => u j

lemma rc_zero : rc (0 : J → ℝ) = 0 := by funext i; simp [rc]

lemma rc_unit {u : J → ℝ} (h : Box u) : disk (rc u) := by
  intro j
  simpa [rc] using h j

lemma zero_near [Fintype J] (F : Series J) (h : ev 0 F = 0) :
    ∀ᶠ u : J → ℝ in 𝓝 0, ‖ev (rc u) F‖ ≤ 1 := by
  have z := (SeriesGradient.derivative F (0 : J → ℝ) (by simp)).continuousAt.tendsto
  have e : SeriesGradient.evaluateReal F (0 : J → ℝ) = ev (rc 0) F :=
    SeriesGradient.eval_eq _ _ (by simp)
  rw [e,rc_zero,h] at z
  filter_upwards [boxes,z.norm.eventually (gt_mem_nhds (by simp : ‖(0:ℂ)‖ < 1))] with u hu r
  have eq : SeriesGradient.evaluateReal F u = ev (rc u) F := SeriesGradient.eval_eq _ _ hu
  rw [← eq]
  exact le_of_lt r

theorem exp_identifies [Fintype J] (F G : Series J) (f : ev 0 F = 0) (g : ev 0 G = 0)
    (h : ∀ᶠ u : J → ℝ in 𝓝 0, Complex.exp (ev (rc u) F) = Complex.exp (ev (rc u) G)) :
    F = G := by
  apply Degrees.germ_ext
  filter_upwards [zero_near F f,zero_near G g,h] with u a b t _
  change ev (rc u) F = ev (rc u) G
  apply sub_eq_zero.mp
  rw [← RootSplit.branch a b,Complex.exp_sub,t,div_self (Complex.exp_ne_zero _),
    Complex.log_one]

#print axioms zero_near
#print axioms exp_identifies
end YMCS.Torus.WilsonLoop.Marked
