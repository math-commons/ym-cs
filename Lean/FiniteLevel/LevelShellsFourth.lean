import LevelShellsEnd
/-!
# A sufficient per-site rate at the output of each transfer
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
namespace Shells
open Extract
open Drift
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
variable {h₂ : ℝ} {I₁ : Laws (site γ.scheme R 0)}
open Vacuum.Angular
open YMCS.LatticePaths
variable {m₀ c₀ : ℕ → ℝ}
variable {f : ℕ → ℝ}
def geom (l : ℕ+) (C : ℝ) (j : ℕ) := (216*C) * (1/(l.val:ℝ))^j

def budgetAt (g : Grid D₀ θ k l.val) (R : Shape3) (C : ℝ) (j : ℕ) :=
  C * Drift.vol (site g.scheme R j) / ((l.val:ℝ)^j)^4

theorem per_site (g : Grid D₀ θ k l.val) (C : ℝ) (hc : 0 ≤ C)
    (u : Standard Q) (e : Q R) (j : ℕ) :
    budgetAt g R C j ≤ geom l C j * (g.scheme.H:ℝ)^3 := by
  have v : FiveBox.vol R ≤ 216 := by linarith [u.size e,faces_vol u e]
  rw [budgetAt,volume_box _ u e]
  have w : (g.scheme.count j:ℝ) = g.scheme.H * (l.val:ℝ)^j := by
    unfold Schedule.count
    push_cast
    rfl
  rw [w,geom,div_pow,one_pow]
  have y : 0 < (l.val:ℝ)^j := by positivity
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left v (show 0 ≤ C * (g.scheme.H:ℝ)^3 by positivity)]

theorem geom_ok (hl : 1 < l.val) (C : ℝ) (hc : 0 ≤ C) :
    (∀ j, 0 ≤ geom l C j) ∧ Summable (geom l C) := by
  have p : 1 < (l.val:ℝ) := by exact_mod_cast hl
  exact ⟨fun _ => by unfold geom; positivity,
    (summable_geometric_of_lt_one (by positivity)
      (by rw [div_lt_iff₀ (by positivity : 0 < (l.val:ℝ)),one_mul]; exact p : 1/(l.val:ℝ) < 1)).mul_left _⟩

#print axioms per_site
#print axioms geom_ok

end Shells

end YMCS.Level.PureGuard
