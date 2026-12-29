import LevelTiltRates
/-!
# Two inequalities and a disk logarithm on the actual retained integral
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.Level.Noise
variable {l : ℕ+} {M : Shape} {τ β r q a u s p α K t δ w : ℝ}
  {W : Comparison.Window l M} {A : Field (fine l M) → ℝ}
  {V : Field M} {U : Field (fine l M)}
  {Z : Form (Slice.bare l M τ A V U)}
open Slice.Continuation.Combined.Axial Smoothing.MatrixData
variable {h b ε η : ℝ} {n d : ℕ}
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step YMCS.Marked.FiniteLevel.Depth
open YMCS.Contour YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
open scoped ENNReal
variable {I : Laws (fine l M)} {ht : 0 ≤ t} {v η₀ : ℝ}
variable {R θ price : ℝ} {φ : Field M → Field (fine l M) → ℝ}
open Metric
variable {f : TiltData l M}
variable {C D c κ a₀ : ℝ}
variable {p₀ : PhaseConstants} {k : ℕ}

/-- Local analytic data only. There is no moment, integral ratio or total
partition function comparison among the assumptions. -/
structure LogTest (p₀ : PhaseConstants) (k : ℕ) (W : Comparison.Window l M)
    (I : Laws (fine l M)) (s t : ℝ) where
  φ : Field M → Field (fine l M) → ℝ
  F : Field M → ℂ → ℂ
  a : Field M → ℝ
  c : Field M → ℝ
  R : ℝ
  disk : 1 < R
  liftPhase : ∀ V ∈ Noise.region M s, LiftedAt W t I V (φ V)
  diff : ∀ V ∈ Noise.region M s, DifferentiableOn ℂ (F V) (ball 0 R)
  val : ∀ V ∈ Noise.region M s, ∀ z ∈ ball (0:ℂ) R,
    Contour.tilt (prior (fine l M)) (weight W t I V) (φ V) z =
      Complex.exp (a V + z * c V + F V z)
  size : ∀ V ∈ Noise.region M s, ∃ B : ℝ,
    2*B*(1/R)^2 ≤ p₀.scale k t * (p₀.A * Forest.count M + energyWeight p₀.κ t V) ∧
    ∀ z ∈ ball (0:ℂ) R, ‖F V z‖ ≤ B
  output : ∀ V ∈ Noise.region M s,
    let change₀ := (a V + (F V Complex.I).re) - (a 1 + (F 1 Complex.I).re);
    -(p₀.C * Forest.count M) - p₀.d₀*t*energy V ≤ change₀ ∧
    change₀ ≤ p₀.C * Forest.count M - (p₀.κ+2*p₀.c^2)*t*energy V

def LogTest.data (z₀ : LogTest p₀ k W I s t) : TiltData l M :=
  ⟨z₀.φ,fun V => p₀.A * Forest.count M + energyWeight p₀.κ t V,
    z₀.F,z₀.a,z₀.c,p₀.scale k t,p₀.exponent M t,z₀.R⟩

theorem LogTest.phase (z₀ : LogTest p₀ k W I s t) (hs : 0 < s)
    (inv : Slice.Admitted I.a) (fund : p₀.Fits k M s t price) (ht : 0 ≤ t) :
    Phase W s t I ht price := by
  have disk : z₀.data.Disk W I s t price :=
    ⟨mul_nonneg p₀.coeff.le (sq_nonneg _),fund.small,z₀.disk,z₀.liftPhase,
      z₀.diff,z₀.val,z₀.size,fund.paid⟩
  have e : z₀.data.Sandwich s t p₀.C (p₀.κ+2*p₀.c^2) p₀.d₀ := z₀.output
  exact disk.phase ht (z₀.data.moment fund.wide p₀.haar (disk.envelope hs.le e)
    p₀.lower fund.high fund.cap inv (a:=p₀.A * Forest.count M) (fun _ _ => rfl) le_rfl)

#print axioms LogTest.phase

end YMCS.Level.PureGuard
