import RayBelow
import PeriodMoving
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
noncomputable section
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
open Comparison Comparison.Window
open MeasureTheory Angular
open Forest (Profile LawIndex component)
open Propagation.Assembly.Moving.Sequence (Level Prefix Coupled Sub)
open YMCS.Ward YMCS.Vertices
open Propagation.Assembly.Moving.Sequence
open Retained
open Forest (Tall count)
namespace Combined.Axial
open Real
variable {l : ℕ+} {τ F D V a : ℝ} {k : ℤ} {M : Shape} {n : ℕ} {p : Setup l τ k}

open Forest.Repeated
namespace RegularCover

variable {N : Shape} {γ K μ σ T T₀ T₁ T₂ x y z : ℝ}
  {Q : ℕ → (ℕ → Level) → Prop}

variable {G H : Shape} {m : ℕ+} {B : ℝ} {j : ℕ}
variable {A C E b d ρ : ℝ} {u : Comparison.Budget}

variable {D' C' : ℝ} {m₀ : ℕ}

variable {ι : Type*} {L : Filter ι} {s : ι → ℝ} {depth : ι → ℕ} {h : ℕ}

open ShortTrace (Settles Below adjusted traceAt normalized)
variable {H₀ : ℝ → ℝ} {v r : ℕ}

/-- Local uniformity at one stopping grid. B is an inverse starting
spacing in coupling units. For each fixed j the domain of integration
has no dependence on n or s. -/
def CapLimits (p : Setup l τ k) (γ D D' V d : ℝ) (H₀ : ℝ → ℝ) :=
  ∀ B : ℝ, 0 < B → ∀ M, Forest.count M < V*B^3 →
    ∀ᶠ j in atTop, ∃ e, Tendsto
      (fun t : ℝ × ℕ => capZ p γ D D' (H₀ (1/(2*B))) d (t.1*l.val^j) (inputGrid l j M) t.2)
      ((𝓝 B) ×ˢ (atTop : Filter ℕ)) (𝓝 e)

set_option maxHeartbeats 600000 in
lemma CapLimits.fixed (a : CapLimits p γ D D' V d H₀)
    (q : 0 < B) (u : Tendsto s L (𝓝 B)) (z : Tendsto depth L atTop) :
    FixedCaps p γ D D' V d H₀ s depth L B := by
  intro h M f
  filter_upwards [a _ (by positivity : 0 < B*l.val^h) M f] with j t
  obtain ⟨e,w⟩ := t
  let t : ι → ℝ × ℕ := fun i => (s i*l.val^h, (depth i-h)-j)
  have b : Tendsto t L ((𝓝 (B*l.val^h)) ×ˢ (atTop : Filter ℕ)) :=
    (u.mul_const ((l.val:ℝ)^h)).prodMk (left_grows (left_grows z h) j)
  have c := w.comp b
  refine ⟨e,?_⟩
  unfold fixedAt zoom left roomAt
  simpa only [Function.comp_def,t] using c

lemma Charges.reference (f : Charges p γ D D' V d H₀)
    (hl : 2 ≤ l.val) (q : 0 < B) :
    ∃ j : ℕ, FitsAt l B V j (doubled 1) := by
  have b := f.1
  have w := ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp
    (grow q hl)).const_mul_atTop b
  exact (w.eventually (eventually_gt_atTop _)).exists

open ShortTrace (RatioLimit moving)
theorem Charges.arbitrary [L.NeBot] (f : Charges p γ D D' V d H₀)
    (hl : 9 ≤ l.val) (a : CapLimits p γ D D' V d H₀)
    (q : 0 < B) (u : Tendsto s L (𝓝 B)) (z : Tendsto depth L atTop)
    (y : FitsAt l B V j N)
    {U : ι → Shape} {P : Axis → ℝ} (t : RatioLimit l depth U L P) (b : ∀ i, 0 < P i) :
    Settles L (moving (adjusted (initial l s depth) k (actualAt l s k depth j N)) U) := by
  have v : ShortTrace.Testing l depth (adjusted (initial l s depth) k
      (actualAt l s k depth j N)) L := f.rectangles hl u q z (a.fixed q u z) y
  refine v.any (by omega) z ?_ t b
  filter_upwards [u.eventually (lt_mem_nhds q)] with i g
  unfold initial
  positivity

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
