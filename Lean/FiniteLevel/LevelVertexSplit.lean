import LevelVertexRead
/-!
# Separating the two physical sectors before taking the coefficient bounds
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
def classical (L : Origin l M → HighSeries l M) : RootIndex l M → HighSeries l M :=
  Sum.elim (fun i => (-1:ℝ) • fromDegree 3 (L i)) (fun _ => 0)

def light (s : Scale l m H) (W : Form (Slice.bare l M τ energy V U))
    (D : Site (fine l M) → HighSeries l M) : RootIndex l M → HighSeries l M :=
  Sum.elim (fun _ => 0)
    (Sum.elim (fun x => fromDegree 1 (D x)) (fun i => fromDegree 1 (jacSeries W s (allowed s) i)))

def lightPrice (s : Scale l m H) (k : ℤ) :=
  max (sourceBound s k * allowed s) (priceJac s (allowed s))

lemma zero_cost (s : Scale l m H) (x : Site (fine l M)) {b : ℝ} (h : 0 ≤ b) :
    BoundAt s x 0 b := by
  unfold BoundAt
  rwa [YMCS.SpatialCost.zeroCost]

lemma zero_entry (n : Slot l M →₀ ℕ) : entry n (0 : HighSeries l M) = 0 :=
  map_zero (projection _)

lemma heavy (L : Origin l M → HighSeries l M) : Fixed (classical L) 2 := by
  rintro (i|i) h
  · exact False.elim (h rfl)
  · rfl

lemma airy (s : Scale l m H) (W : Form (Slice.bare l M τ energy V U))
    (D : Site (fine l M) → HighSeries l M) : Fixed (light s W D) 0 := by
  rintro (i|i) h
  · rfl
  · exact False.elim (h rfl)

#print axioms heavy
#print axioms airy

end Vertex

end YMCS.Level.PureGuard
