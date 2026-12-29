import LevelDressedHeavy
/-!
# Exact cubic Taylor remainder in the physical high coordinates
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
lemma bare_at_zero :
    Slice.bare l M 1 A V U 0 = costAt A V U := by
  rw [Slice.bare,show (0 : Space2 l M).ofLp = 0 from rfl,still]
  rfl

theorem cubic (a : Heavy s Z C L)
    (u : Slot l M → ℝ) (h : ∀ i, |u i| ≤ 1) :
    ∑ i, evaluate (unitPoint u h) (fromDegree 3 (L i)) =
      Complex.ofReal (costAt A V (shifted Z U (scaleHigh s) u) - costAt A V U - (scaleHigh s)^2 * length2 u / 2) := by
  let y := Slice.offset Z (scaleHigh s) (Slice.wave u)
  let f (x : ℝ) := Slice.bare l M 1 A V U (x • y)
  have p := Z.second y
  rw [show y = Slice.offset Z (scaleHigh s) (Slice.wave u) from rfl,form_square] at p
  have t : Tendsto (fun x => 2 * (f x - f 0) / x^2) (𝓝[≠] 0)
      (𝓝 ((scaleHigh s)^2 * length2 u)) := by
    simpa only [f,zero_smul,y,length2] using p
  have v (x : ℝ) (hx : |x| ≤ 1) := a.reads (x • u) (YMCS.Degrees.inside u h hx)
  simp only [wave_scale,offset_scale] at v
  have d := subtract_three L u h f _ t v
  simp only [f,one_smul,zero_smul,bare_at_zero] at d
  rw [d]
  simp only [Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_ofNat]
  rfl

#print axioms cubic

end Dressed

end YMCS.Level.PureGuard
