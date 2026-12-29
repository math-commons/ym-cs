import DeterminantRows
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Comparison
open Prediction Cells Slice Schur.Estimate LatticePaths
noncomputable section
variable {M : Shape} {l : ℕ+}

open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.Degrees YMCS.Vertices
open YMCS.Ward
variable {τ : ℝ} (W : Form (Slice.bare l M τ energy 1 1))

variable {z m H β : ℝ} (s : Scale l m H) {k : ℤ}
    {D : Site (fine l M) → HighSeries l M}

open YMCS.RootCount YMCS.PhysicalRows YMCS.Ward.Path
variable {L : Origin l M → HighSeries l M} {P Q : Parameters} {C q : ℝ}

variable [LinearOrder (Free l M)]

namespace RawThree
variable {α : Type} [Countable α] {V : Input (Free l M) α Colour.Triple ℂ}
    {src : α → Bool} (r : RawThree V src W P β k) (p : Setup P Q q)

def sources : FourSources (Laws.start (fine l M) β k) W Q q := by
  have d : YMCS.PhysicalRows.Data V P Q src q := ⟨p,r.bound,r.order⟩
  refine ⟨YMCS.PhysicalRows.common V P src,changePart V P src,fun _ => 0,
    fun X => ((2*(changePart V P src X).re:ℝ):ℂ),fun _ => 0,d.phys,d.empty,
    d.doubled,d.empty,?_,?_,?_,?_⟩
  · intro X
    rw [Complex.zero_re,Complex.ofReal_re]
    ring
  · rw [ReadsOn,p.step,p.size]
    intro X x
    exact signed_real W (r.both X x).1 (r.both X x).2
  · rw [ReadsOn,p.step,p.size]
    intro X x
    rw [add_zero]
    have e := pure_real W (r.both X x).1
    rw [show density β 0 = fun Z : Field (fine l M) => (gauge β Z:ℂ)
      from funext (empty_eq β)] at e
    exact e
  · rw [ReadsOn,p.step,p.size]
    intro X x
    exact pair_real W (r.both X x).1 (r.both X x).2

end RawThree

theorem first_sources (c : Controls m H W) (a : Tuning s (price s τ k) P)
    (u : OutputUnits β l P.t) (p : Setup P Q q) :
    Nonempty (FourSources (Laws.start (fine l M) β k) W Q q) := by
  have y := first_range W
  have i := (show allowed s ≤ s.limit from min_le_left _ _)
  have b := small_one (M := fine l M) s.window.e
  obtain ⟨η,g⟩ := chart_size s.recipe.pos
  obtain ⟨L,d⟩ := classical_expansion W s c y b g (small_one g.e) (allowed_pos s).le i τ
  obtain ⟨D,t⟩ := high_ratio W s c y b k (allowed_pos s).le i
  exact ⟨RawThree.sources W (raw_rows W s c a d t u) p⟩

end
end YMCS.Torus.Vacuum.Comparison
