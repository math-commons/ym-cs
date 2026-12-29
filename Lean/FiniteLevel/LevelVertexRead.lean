import LevelVertexTerm
/-!
# Exact analytic bounds for physical high series with a single surplus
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
def value (s : Scale l m H) (t δ : ℝ) (G : RootIndex l M → HighSeries l M) (X : Modes l M) :=
  Group.read (words l M) (c s t δ G) (Group.point (δ/t) X)

theorem read (ht : 0 < t) (hd : 0 < δ) (cut : 5*δ ≤ highRadius s)
    (b : Anchored s C G) (X : Modes l M) (hx : X ∈ Comparison.Window.balls l M (δ/t)) :
    value s t δ G X = test G t (arg s t X) (small ht hd cut hx) := by
  let T : Set (RootIndex l M × (Slot l M →₀ ℕ)) := {d | surplus d.1 < deg d.2}
  have j : Function.support (summand G t (arg s t X)) ⊆ T := by
    intro d h
    by_contra n
    change ¬ surplus d.1 < deg d.2 at n
    exact h (by simp [summand,b.starts d.1 d.2 (not_lt.mp n)])
  have y := (hasSum_subtype_iff_of_support_subset j).mpr
    (test_sum G (small ht hd cut hx) t)
  exact (tsum_congr (match_term s ht hd G X)).trans y.tsum_eq

theorem parts (ht : 0 < t) (hd : 0 < δ) (cut : 5*δ ≤ highRadius s)
    (fixed : Fixed G q) (a : Anchored s C G)
    {b : ℝ} (hb : 0 ≤ b) (cost : price s t δ q * supportPrice s C ≤ b*(δ/t)^2) :
    Source.Represents b (δ/t) (fun X => ((value s t δ G X).re:ℂ)) ∧
    Source.Represents b (δ/t) (fun X => ((value s t δ G X).im:ℂ)) := by
  have v : Group.Paid (words l M) (c s t δ G) (b*(δ/t)^2) :=
    fun F i => (pays ht hd cut fixed a F i).trans cost
  exact ⟨v.real hb (by positivity),v.imag hb (by positivity)⟩

#print axioms read
#print axioms parts

end Vertex

end YMCS.Level.PureGuard
