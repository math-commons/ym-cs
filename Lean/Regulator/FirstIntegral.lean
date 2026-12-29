import FirstStationary

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution WilsonFree

open YMCS.Degrees

open YMCS.RootCount
variable {m H : ℝ} (s : Scale l m H)
open MeasureTheory
open YMCS.Vertices YMCS.OutputRow YMCS.PatchLaw
variable (G : RootIndex l M → HighSeries l M)
variable {P : Parameters} {C : ℝ}
variable (μ : Measure Colour.Triple) [μ.IsAddHaarMeasure]
    {τ : ℝ} {V : Field M} {U : Field (fine l M)}
    (W : Form (bare l M τ energy V U)) {β : ℝ} {k : ℤ}

open YMCS.Conditioned
open YMCS.RootSplit
variable [LinearOrder (Free l M)]


def windowHigh (s : Scale l m H) (τ : ℝ) (k : ℤ) :=
  cutoff s (dataPrice s τ k (allowed s))

def Response (s : Scale l m H) (W : Form (bare l M τ energy V U))
    (μ : Measure Colour.Triple) (β : ℝ) (k : ℤ) (t : ℝ) (c : Free l M → Finset (Free l M) → ℂ) :=
  LocalLog (expectation μ W β k t (windowHigh s τ k)) ((t/windowHigh s τ k)^2) c

variable {B : UnitWilson l M τ} {q : ℝ} (f : FirstChart s τ B q)

include f in
theorem FirstChart.edge {t : ℝ} (p : 0 < t) {g : Frames M}
    (h : Small q V) (j : Small q (rotate g V))
    (W₀ : Form (bare l M τ energy V (B.center V)))
    (W₁ : Form (bare l M τ energy (rotate g V) (B.center (rotate g V))))
    {c d : Free l M → Finset (Free l M) → ℂ}
    (b : Response s W₀ μ β k t c) (a : Response s W₁ μ β k t d) (x : Free l M) :
    part d x = part c x :=
  part_rotation μ W₀ W₁ rfl (f.pairs _ _ h j) p (cutoff_pos _ _) b a x

include f in
theorem FirstChart.integral (h : Small q V) :
    ∃ W : Form (bare l M τ energy V (B.center V)), Controls m H W ∧
      ∀ (k : ℤ) (β t : ℝ), 0 < t → t < windowHigh s τ k → OutputUnits β l t →
        ∃ c, Response s W μ β k t c := by
  obtain ⟨W,b,e⟩ := (f.local_form V h).2
  refine ⟨W,b,?_⟩
  intro k β t p j v
  obtain ⟨G,w⟩ := e β k
  obtain ⟨P,a,r,y,u⟩ := tune s p j
  have d := fixed_log s G μ W w a (by rwa [r])
  rw [r,y,u] at d
  exact ⟨_,d⟩

/-- No input high estimate or stationary solver is assumed. The
output field is real and restricted to the finite-torus chart. -/
theorem first_integral (l : ℕ+) (hl : 2 ≤ l.val) {τ : ℝ} (ht : 0 < τ) :
    ∃ m H, ∃ s : Scale l m H, (∀ k, 0 < windowHigh s τ k) ∧
      ∀ M, ∃ (B : UnitWilson l M τ) (q : ℝ), FirstChart s τ B q ∧
        ∀ [LinearOrder (Free l M)] (μ : Measure Colour.Triple) [μ.IsAddHaarMeasure],
          ∀ V, Small q V →
            ∃ W : Form (bare l M τ energy V (B.center V)), Controls m H W ∧
              ∀ (k : ℤ) (β t : ℝ), 0 < t → t < windowHigh s τ k → OutputUnits β l t →
                ∃ c, Response s W μ β k t c := by
  obtain ⟨m,H,s,h⟩ := first_chart l hl ht
  refine ⟨m,H,s,fun k => cutoff_pos s _,fun N => ?_⟩
  obtain ⟨B,q,g⟩ := h N
  refine ⟨B,q,g,?_⟩
  intro _ ν _ V j
  exact FirstChart.integral s ν g j


end
end YMCS.Torus.Vacuum.Slice
