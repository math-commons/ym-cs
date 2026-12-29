import DistantMask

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


variable {t δ : ℝ} {c : Free l M → Finset (Free l M) → ℂ}

omit [μ.IsAddHaarMeasure] in
theorem StrongResponse.tail (h : StrongResponse s W μ β k t δ c)
    (x : Free l M) (A B : Finset (Free l M)) (R : ℝ)
    (same : ∀ y, dist (anchor l M x) (anchor l M y) < R → (y ∈ A ↔ y ∈ B)) :
    let I := expectation μ W β k t δ
    ‖YMCS.RootSplit.delta I x A - YMCS.RootSplit.delta I x B‖ ≤
      Real.exp (-(rateOut s * R)) * (t/windowHigh s τ k)^2 := by
  intro I
  have d := YMCS.SpatialLog.distant (anchor l M) (rate_pos s).le h.1.masks (h.2 x) A B R same
  have erase (F : Finset (Free l M)) :
      @Finset.erase _ (fun a b => LinearOrder.toDecidableEq a b) F x = F.erase x := by
    ext; simp
  unfold YMCS.RootSplit.delta at d ⊢
  simp only [erase] at d
  exact d

theorem StrongResponse.gauge_pair {g : Frames M} {V' : Field M} {U' : Field (fine l M)}
    (W' : Form (bare l M τ energy V' U')) (v : V' = rotate g V)
    (u : U' = rotate (expand l M g) U) (p : 0 < t) (e : 0 < δ)
    {c' : Free l M → Finset (Free l M) → ℂ}
    (b : StrongResponse s W μ β k t δ c) (d : StrongResponse s W' μ β k t δ c') :
    c' = c := by
  subst V' U'
  exact same_groups d.1.masks b.1.masks (expect_rotation μ W W' p e β k)

/-- At fixed dilation and mismatch coupling, all cutoff and decay
constants for the unmarked high integral precede the choice of
periods. Only the real background domain q may depend on them. -/
theorem first_uniform (l : ℕ+) (hl : 2 ≤ l.val) {τ : ℝ} (ht : 0 < τ) :
    ∃ m H, ∃ s : Scale l m H, 0 < rateOut s ∧ (∀ k, 0 < windowHigh s τ k) ∧
      ∀ M, ∃ (B : UnitWilson l M τ) (q : ℝ), FirstChart s τ B q ∧
        ∀ [LinearOrder (Free l M)] (μ : Measure Colour.Triple) [μ.IsAddHaarMeasure],
          ∀ V, Small q V →
            ∃ W : Form (bare l M τ energy V (B.center V)), Controls m H W ∧
              ∀ (k : ℤ) (β t δ : ℝ), 0 < t → t ≤ δ → δ ≤ windowHigh s τ k →
                t < windowHigh s τ k → OutputUnits β l t →
                  ∃ c, StrongResponse s W μ β k t δ c := by
  obtain ⟨m,H,s,h⟩ := first_chart l hl ht
  refine ⟨m,H,s,rate_pos s,fun k => cutoff_pos s _,fun N => ?_⟩
  obtain ⟨B,q,g⟩ := h N
  refine ⟨B,q,g,?_⟩
  intro _ ν _ V j
  exact FirstChart.uniform s ν g j


end
end YMCS.Torus.Vacuum.Slice
