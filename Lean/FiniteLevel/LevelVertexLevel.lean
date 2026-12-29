import LevelVertexPair
/-!
# Linear dependence on the Chern–Simons level only in the sector without a scale loss
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Vertex
open YMCS.Torus YMCS.Torus.Vacuum Slice
open Cells Schur.Estimate YMCS.LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series YMCS.Degrees YMCS.RootCount
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
variable {l : ℕ+} {M : Shape} {m H : ℝ} {t δ C : ℝ}
    {s : Scale l m H} {G : RootIndex l M → HighSeries l M} {q : ℕ}
variable {V : Field M} {U : Field (fine l M)} {τ β : ℝ}
    {W : Form (Slice.bare l M τ energy V U)} {k : ℤ}
    {L : Origin l M → HighSeries l M} {D : Site (fine l M) → HighSeries l M}
variable {ε J : ℝ} {n : ℕ}
theorem root_nn (s : Scale l m H) : 0 ≤ rootPrice s := by
  have a := s.disk.data.pos
  have z : 0 < 1 - Real.exp (-(s.r/2)/3) := sub_pos.mpr
    (Real.exp_lt_one_iff.mpr (by linarith))
  rw [rootPrice,YMCS.RootCount.price]
  positivity

lemma positive (s : Scale l m H) (x : ℝ) : 0 ≤ supportPrice s x :=
  mul_nonneg (root_nn s) (mul_nonneg (weightLoss_pos s).le (le_max_of_le_left zero_le_one))

theorem light_le (s : Scale l m H) (hn : 1 ≤ n) :
    supportPrice s (lightPrice s n) ≤ n * supportPrice s (lightPrice s 1) := by
  have a : (1:ℝ) ≤ n := by exact_mod_cast hn
  have e : sourceBound s n * allowed s = n * (sourceBound s 1 * allowed s) := by
    simp [sourceBound]
    ring
  have u : max 1 (lightPrice s 1) ≤ (n:ℝ) * max 1 (lightPrice s 1) :=
    le_mul_of_one_le_left (le_max_of_le_left zero_le_one) a
  have b : max 1 (lightPrice s n) ≤ n * max 1 (lightPrice s 1) := by
    unfold lightPrice
    rw [e]
    exact max_le ((le_max_left _ _).trans u) (max_le
      (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_right _ _)) (by positivity))
      ((le_max_right _ _).trans ((le_max_right _ _).trans u)))
  rw [supportPrice,supportPrice]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b
    (weightLoss_pos s).le) (root_nn s)).trans_eq ?_
  ring

#print axioms light_le

end Vertex

end YMCS.Level.PureGuard
