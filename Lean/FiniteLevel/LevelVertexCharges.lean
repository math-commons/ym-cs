import LevelVertexSplit
/-!
# The classical price is independent of the Chern–Simons level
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
open YMCS.SpatialCost

theorem class_row (a : Expansion s W τ (allowed s) V U L) :
    Anchored s (classPrice s τ) (classical L) := by
  constructor
  · rintro (i|j)
    · simp only [BoundAt,home,classical,Sum.elim_inl,scaleCost,abs_neg,abs_one,one_mul]
      exact (select_bound _ _ _).trans (a.price i)
    exact zero_cost _ _ (le_max_of_le_left (by unfold onFaces; positivity))
  rintro (i|j) n hn
  · have t : deg n ≤ 2 := hn
    simp only [classical,Sum.elim_inl,AbsoluteSeries.scale,
      low_zero 3 _ (by omega : deg n < 3),smul_zero]
  exact zero_entry _

theorem light_row (b : Relative W s U k (allowed s) D) (h : Controls m H W) :
    Anchored s (lightPrice s k) (light s W D) := by
  constructor
  · rintro (i|x|j)
    · exact zero_cost _ _ (le_max_of_le_right (by unfold priceJac; positivity))
    · simp only [BoundAt,home,light,Sum.elim_inl,Sum.elim_inr,id]
      exact ((select_bound _ _ _).trans (b.bound x)).trans (le_max_left _ _)
    simp only [BoundAt,home,light,Sum.elim_inr]
    exact ((select_bound _ _ _).trans
      ((full_jacobian W s h (first_range W) (allowed_pos s).le le_rfl).1 j)).trans
        (le_max_right _ _)
  rintro (i|x|j) n hn
  · exact zero_entry _
  · exact low_zero 1 _ (Nat.lt_succ_of_le hn)
  exact low_zero 1 _ (Nat.lt_succ_of_le hn)

#print axioms class_row
#print axioms light_row

end Vertex

end YMCS.Level.PureGuard
