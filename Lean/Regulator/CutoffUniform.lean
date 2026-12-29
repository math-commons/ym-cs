import PhysicalSupports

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


lemma tuning {δ t : ℝ} (p : 0 < t) (j : t ≤ δ) (h : δ ≤ cutoff s C) (b : t < cutoff s C) :
    ∃ P, Tuning s C P ∧ P.t = t ∧ P.δ = δ ∧ P.u = cutoff s C := by
  obtain ⟨P,v,f,a,u⟩ := tune s p b
  have k : P.C*δ/P.r ≤ 1/4 := by
    refine le_trans ?_ P.ball
    have e := P.hc
    have y := P.rp
    have z : δ ≤ P.δ := h.trans_eq a.symm
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left z (zero_le_one.trans e)) y.le
  let Q : Parameters := { P with δ := δ, td := f.le.trans j, ball := k }
  exact ⟨Q,⟨v.radius,v.price,v.slack⟩,f,rfl,u⟩

def StrongResponse (s : Scale l m H) (W : Form (bare l M τ energy V U))
    (μ : Measure Colour.Triple) (β : ℝ) (k : ℤ) (t δ : ℝ) (c : Free l M → Finset (Free l M) → ℂ) :=
  LocalLog (expectation μ W β k t δ) ((t/windowHigh s τ k)^2) c ∧
    TotalCost s c ((t/windowHigh s τ k)^2)

variable {B : UnitWilson l M τ} {q : ℝ} (f : FirstChart s τ B q)

include f in
theorem FirstChart.uniform (h : Small q V) :
    ∃ W : Form (bare l M τ energy V (B.center V)), Controls m H W ∧
      ∀ (k : ℤ) (β t δ : ℝ), 0 < t → t ≤ δ → δ ≤ windowHigh s τ k → t < windowHigh s τ k →
        OutputUnits β l t → ∃ c, StrongResponse s W μ β k t δ c := by
  obtain ⟨W,b,e⟩ := (f.local_form V h).2
  refine ⟨W,b,?_⟩
  intro k β t δ p j u r v
  obtain ⟨G,w⟩ := e β k
  obtain ⟨P,a,y,o,i⟩ := tuning s p j u r
  have d := fixed_log s G μ W w a (by rwa [y])
  have l := spatial_log s G μ w.bound a
  rw [y,o,i] at d
  rw [y,i] at l
  exact ⟨_,d,l⟩


end
end YMCS.Torus.Vacuum.Slice
