import LevelDriftIdentity
/-!
# A real log entry after the stationary normalization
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
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
open Schur.Window Schur.Window.Density
open ScoreRows.Propagation.VacuumDensity.Mixed
variable {l : ℕ+} {M : Shape} {r K ε β y h a : ℝ}
open ScoreRows.Propagation.VacuumDensity
open Slice.Continuation.Combined.Axial Smoothing.MatrixData
open YMCS.Marked.FiniteLevel.FiveBox.LocalDet
open scoped ComplexConjugate
variable {U V W : Field M} {g : Frames M} {A : Field M → ℝ} {C : Schur.Cov M}
  {G : Dens M} {I : Laws M} {P : Plan l 1} {n k : ℕ} {J t ρ : ℝ}
variable {F : Field M → ℝ} {c q : ℝ} {hr : 0 < r}
variable {ht : 0 < t} {D : Field M → ℝ}
variable {s b u η : ℝ}
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step YMCS.Marked.FiniteLevel.Depth
open YMCS.Contour YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
open scoped ENNReal
variable {p₀ : PhaseConstants} {W₀ : Comparison.Window l M} {I₀ : Laws (fine l M)}
variable {m d n₀ j b₀ : ℕ} {v w p δ σ θ z u₀ α D₀ E : ℝ}
  {γ : Grid D₀ θ k l.val} {R : Shape3} {X : ℕ → Record} {x : Record}

variable {i : ℕ} {Y : Shape3 → ℕ → Record} {Q : Shape3 → Prop} {L : ℝ}

variable {w ξ D₁ τ : ℝ}
namespace Drift
open Orbit
open Tent
variable {L₀ θ₀ ρ₀ q₁ w₁ D₂ : ℝ} {m₁ : ℕ}
variable {src : AngularTest.Setup γ P a h s δ p w r u₀ d m m₁ t J ρ ρ₀ w₁ q₁ τ D₁ p₀}
open YMCS.Marked.InfiniteBox
open YMCS.Marked.FiniteLevel.MixedUV
open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
open YMCS.Marked.InfiniteBox.FiniteRead.Fusion
open YMCS.Marked.XJ.Match.Compatible
open Chosen
variable {m₂ : ℕ} {K₁ h₁ : ℝ}
variable {α₁ D : ℝ}
variable (b : Link P a h s δ p w r d i)
def height (x : Record) := Real.log ‖vacuum x‖

def Entry (l : ℕ+) (ξ δ D : ℝ) (k : ℕ) (x y : Record) (f : ℝ) :=
  0 < f ∧ vacuum x ≠ 0 ∧ vacuum y ≠ 0 ∧
    |height y - height x - Real.log f| ≤ reserve l ξ δ D k x - reserve l ξ δ D k y

theorem entry (hl : 2 ≤ l.val) (pos : 0 < ξ) (low : ξ ≤ 1/2) (he : Source.Budget ε)
    (hd : 0 < δ) (ph : 0 < h) (ha : 0 < h₁) (inv : Slice.Admitted b.I.a)
    (hn : 0 ≤ K) (cost : K ≤ D)
    (eq : Slope.Check (ξ*ε) K k b.E b.I h₁ δ (√(b.β/l.val))⁻¹) :
    Entry l ξ δ D k b.input b.output (priceAt b) := by
  obtain ⟨e,y,w,z,r₁,_,c⟩ := one_link b pos low he hd ph ha inv eq
  refine ⟨e,y,w,?_⟩
  have hb := (div_pos_iff_of_pos_right (by positivity : 0 < (l.val:ℝ))).mp b.pos
  have ex : height b.output = Real.log (priceAt b) + height b.input + z.re := by
    rw [height,c,norm_mul,norm_mul,Complex.norm_exp,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos e,Real.log_mul (mul_ne_zero e.ne' (norm_ne_zero_iff.mpr y))
      (Real.exp_pos _).ne',Real.log_exp,Real.log_mul e.ne' (norm_ne_zero_iff.mpr y)]
    rfl
  rw [ex,show Real.log (priceAt b) + height b.input + z.re -
    height b.input - Real.log (priceAt b) = z.re by ring]
  exact r₁.trans (spend hl pos hn cost hb)

#print axioms entry

end Drift

end YMCS.Level.PureGuard
