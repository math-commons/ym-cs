import LevelDressedRatio
/-!
# Support and degree of both parts of a later step
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology ContDiff
namespace YMCS.Level.PureGuard
namespace Dressed
open YMCS.Torus YMCS.Torus.Vacuum Slice
open Cells Schur.Estimate YMCS.LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series YMCS.Degrees YMCS.RootCount
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
variable {l : ℕ+} {M : Shape} {m H : ℝ} {t δ C : ℝ}
    {s : Scale l m H} {G : RootIndex l M → HighSeries l M}
variable {V : Field M} {U : Field (fine l M)} {τ β : ℝ}
    {F : Space2 l M → ℝ} {W : Form F}
    {L : Origin l M → HighSeries l M} {D : Site (fine l M) → HighSeries l M}
variable {ε J : ℝ} {n : ℕ}
open YMCS.HighForm.Series YMCS.MeanSeries YMCS.SpatialCost YMCS.RowSubstitution WilsonFree
open Slice.Continuation
variable {α B z r ρ : ℝ}
open ScoreRows ScoreRows.Propagation Assembly YMCS.SeriesGradient YMCS.ClassicalTail
variable {η y h : ℝ} {R : Dens (fine l M)} {hr : 0 ≤ r}
variable {A : Field (fine l M) → ℝ} {Z : Form (Slice.bare l M 1 A V U)}
  {Y : Field (fine l M) → ℂ} {d : ℝ}
open Weighted
variable {C₁ K : ℝ} {i : ℕ}
open Schur.Window Schur.Window.Density
variable {I : Comparison.Laws (fine l M)} {ht : 0 < t} {A₀ : Field (fine l M) → ℝ}
open Vertex
def lightPart (s : Scale l m H) (Z : Form F) (D : Site (fine l M) → HighSeries l M) :
    RootIndex l M → HighSeries l M :=
  Sum.elim (fun _ => 0)
    (Sum.elim (fun x => fromDegree 1 (D x)) (fun i => fromDegree 1 (jacSeries Z s (allowed s) i)))

def fee (s : Scale l m H) (K : ℝ) := max K (priceJac s (allowed s))

lemma airy_part : Fixed (lightPart s Z D) 0 := by
  rintro (i|i) h
  · rfl
  · exact False.elim (h rfl)

theorem bulk_row (a : Heavy s Z C L) :
    Anchored s (bulk s C) (classical L) := by
  constructor
  · rintro (i|j)
    · simp only [BoundAt,home,classical,Sum.elim_inl,scaleCost,abs_neg,abs_one,one_mul]
      exact (select_bound _ _ _).trans (a.price i)
    exact zero_cost _ _ (le_max_of_le_right (by unfold onMismatch; positivity))
  rintro (i|j) n hn
  · have t : deg n ≤ 2 := hn
    simp only [classical,Sum.elim_inl,AbsoluteSeries.scale,
      low_zero 3 _ (by omega : deg n < 3),smul_zero]
  exact zero_entry _

theorem fee_row (b : Light s Z K β I D) (h : Bound s Z) :
    Anchored s (fee s K) (lightPart s Z D) := by
  constructor
  · rintro (i|x|j)
    · exact zero_cost _ _ (le_max_of_le_right (by unfold priceJac; positivity))
    · simp only [BoundAt,home,lightPart,Sum.elim_inl,Sum.elim_inr,id]
      exact ((select_bound _ _ _).trans (b.price x)).trans (le_max_left _ _)
    simp only [BoundAt,home,lightPart,Sum.elim_inr]
    exact ((select_bound _ _ _).trans
      ((jacobian h (allowed_pos s).le le_rfl).1 j)).trans
        (le_max_right _ _)
  rintro (i|x|j) n hn
  · exact zero_entry _
  · exact low_zero 1 _ (Nat.lt_succ_of_le hn)
  exact low_zero 1 _ (Nat.lt_succ_of_le hn)

#print axioms bulk_row
#print axioms fee_row

end Dressed

end YMCS.Level.PureGuard
